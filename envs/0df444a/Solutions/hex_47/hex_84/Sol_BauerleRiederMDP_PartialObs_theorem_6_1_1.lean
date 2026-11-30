-- Prove2me | solution 1 for BauerleRiederMDP.PartialObs.theorem_6_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:04:23.049874+00:00
-- url     : https://prove2.me/submissions/c0b6a835-d66a-4bb8-8408-14be669d58bc

import Mathlib
import Definitions.hex_64.hex_0a.Def_BauerleRiederMDP_PartialObs_FM61
import Definitions.hex_c4.hex_5c.Def_BauerleRiederMDP_PartialObs_IsUtility
import Definitions.hex_86.hex_d1.Def_BauerleRiederMDP_PartialObs_J
import Definitions.hex_7e.hex_eb.Def_BauerleRiederMDP_PartialObs_twValue
import Definitions.hex_44.hex_00.Def_BauerleRiederMDP_PartialObs_IsMaximizer
import Definitions.hex_f4.hex_3d.Def_BauerleRiederMDP_PartialObs_markovStrategy
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
open BauerleRiederMDP.RegimeSwitching (eint)
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ}
noncomputable def pred (M : Market EY d) (ρ : ProbabilityMeasure EY) : Measure (Fin d → ℝ) :=
  (ρ : Measure EY).bind M.QR
noncomputable def Qp (M : Market EY d) (i : ℝ) (v : ℝ → ProbabilityMeasure EY → EReal)
    (x : ℝ) (ρ : ProbabilityMeasure EY) (a : Fin d → ℝ) : EReal :=
  eint (pred M ρ) (fun z => v ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z))
noncomputable def W (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) :
    ℕ → ℝ → ProbabilityMeasure EY → EReal
  | 0 => fun x _ => ((U x : ℝ) : EReal)
  | n + 1 => fun x ρ => ⨆ a ∈ Dset M i domU x, Qp M i (W M i domU U n) x ρ a
noncomputable def Wt (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (ρ : ProbabilityMeasure EY) : EReal :=
  domU.indicator (fun x' => W M i domU U n x' ρ) x
noncomputable def c0 (domU : Set ℝ) (U : ℝ → ℝ) : EReal := ⨅ x ∈ domU, ((U x : ℝ) : EReal)
noncomputable def Wb (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) (n : ℕ) (w : ℝ)
    (ρ : ProbabilityMeasure EY) : EReal :=
  if 0 < w then W M i domU U n w ρ else if w = 0 then c0 domU U else ⊥
def Dbar (M : Market EY d) (x : ℝ) : Set (Fin d → ℝ) :=
  {a | ∀ y, ∀ᵐ z ∂M.QR y, 0 ≤ x + a ⬝ᵥ z}
noncomputable def Qb (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (ρ : ProbabilityMeasure EY) (a : Fin d → ℝ) : EReal :=
  eint (pred M ρ) (fun z => Wb M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z))
def kerL (M : Market EY d) : Submodule ℝ (Fin d → ℝ) where
  carrier := {a | ∀ y, ∀ᵐ z ∂M.QR y, a ⬝ᵥ z = 0}
  add_mem' := by
    intro a b ha hb y
    filter_upwards [ha y, hb y] with z h1 h2
    simp [add_dotProduct, h1, h2]
  zero_mem' := by
    intro y
    exact Filter.Eventually.of_forall (fun z => by simp)
  smul_mem' := by
    intro c a ha y
    filter_upwards [ha y] with z h1
    simp [smul_dotProduct, h1]
noncomputable def kerC (M : Market EY d) : Submodule ℝ (Fin d → ℝ) :=
  Classical.choose (Submodule.exists_isCompl (kerL M))
theorem isCompl_kerL (M : Market EY d) : IsCompl (kerL M) (kerC M) :=
  Classical.choose_spec (Submodule.exists_isCompl (kerL M))
noncomputable def prj (M : Market EY d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  (kerC M).subtype ∘ₗ Submodule.linearProjOfIsCompl (kerC M) (kerL M) (isCompl_kerL M).symm
structure Hyp (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) : Prop where
  hi : 0 ≤ i
  hdomU : domU = Set.Ici 0 ∨ domU = Set.Ioi 0
  hU : IsUtility domU U
  hFM : FM61 M
  hD : ∀ (x : ℝ) (y y' : EY),
      {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y, (1 + i) * (x + a ⬝ᵥ z) ∈ domU} =
        {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y', (1 + i) * (x + a ⬝ᵥ z) ∈ domU}
structure WGood (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) (n : ℕ) : Prop where
  fin : ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
    W M i domU U n x ρ ≠ ⊥ ∧ W M i domU U n x ρ ≠ ⊤
  lower : ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
    ((U ((1 + i) ^ n * x) : ℝ) : EReal) ≤ W M i domU U n x ρ
  upper : ∃ A B : ℝ, 0 ≤ B ∧ ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
    W M i domU U n x ρ ≤ ((A + B * x : ℝ) : EReal)
  meas : Measurable (fun p : ℝ × ProbabilityMeasure EY => Wt M i domU U n p.1 p.2)
  mono : ∀ ρ : ProbabilityMeasure EY, StrictMonoOn (fun x => W M i domU U n x ρ) domU
  conc : ∀ ρ : ProbabilityMeasure EY,
    StrictConcaveOn ℝ domU (fun x => (W M i domU U n x ρ).toReal)
  cont : ∀ ρ : ProbabilityMeasure EY, ContinuousOn (fun x => W M i domU U n x ρ) domU
  lim0 : ∀ ρ : ProbabilityMeasure EY,
    Tendsto (fun x => W M i domU U n x ρ) (𝓝[>] 0) (𝓝 (c0 domU U))
  zero : domU = Set.Ici 0 → ∀ ρ : ProbabilityMeasure EY, W M i domU U n 0 ρ = ((U 0 : ℝ) : EReal)
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ}
theorem A_measurable_G (M : Market EY d) :
    Measurable (fun q : (ProbabilityMeasure EY × (Fin d → ℝ)) × EY =>
      ∫⁻ y, M.qR y q.1.2 * M.qY y q.2 ∂(q.1.1 : Measure EY)) := by
  let κ : Kernel ((ProbabilityMeasure EY × (Fin d → ℝ)) × EY) EY :=
    ⟨fun q => (q.1.1 : Measure EY), measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)⟩
  have : IsMarkovKernel κ := ⟨fun q => by simp only [κ]; exact q.1.1.2⟩
  have hF : Measurable (Function.uncurry fun (q : (ProbabilityMeasure EY × (Fin d → ℝ)) × EY)
      (y : EY) => M.qR y q.1.2 * M.qY y q.2) := by
    have h1 := M.measurable_qR
    have h2 := M.measurable_qY
    refine Measurable.mul ?_ ?_
    · exact h1.comp (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
    · exact h2.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact hF.lintegral_kernel_prod_right (κ := κ)
noncomputable def A_cst (M : Market EY d) (ρ : ProbabilityMeasure EY) (z : Fin d → ℝ) : ℝ≥0∞ :=
  ∫⁻ y', ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) ∂M.nu
theorem A_Phi_pos (M : Market EY d) (ρ : ProbabilityMeasure EY) (z : Fin d → ℝ)
    (h : A_cst M ρ z ≠ 0 ∧ A_cst M ρ z ≠ ⊤) :
    (M.Phi ρ z : Measure EY) = (A_cst M ρ z)⁻¹ •
      M.nu.withDensity (fun y' => ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY)) := by
  have e : M.Phi ρ z = _ := dif_pos h
  rw [e]
  rfl
theorem A_Phi_neg (M : Market EY d) (ρ : ProbabilityMeasure EY) (z : Fin d → ℝ)
    (h : ¬ (A_cst M ρ z ≠ 0 ∧ A_cst M ρ z ≠ ⊤)) : M.Phi ρ z = ρ := by
  unfold Market.Phi
  unfold A_cst at h
  exact dif_neg h
theorem measurable_Phi (M : Market EY d) :
    Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) => M.Phi p.1 p.2) := by
  have hG := A_measurable_G M
  have hc : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
      ∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) := by
    have := M.sigmaFinite_nu
    exact hG.lintegral_prod_right'
  have hcoe : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
      ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY)) := by
    classical
    refine Measure.measurable_of_measurable_coe _ (fun C hC => ?_)
    have hS : MeasurableSet {p : ProbabilityMeasure EY × (Fin d → ℝ) |
        (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
        (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤} :=
      (hc (measurableSet_singleton 0).compl).inter (hc (measurableSet_singleton ⊤).compl)
    have hI : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
        ∫⁻ y' in C, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) := by
      have := M.sigmaFinite_nu
      exact hG.lintegral_prod_right'
    have heq : (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
        ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY) C) =
        Set.piecewise {p : ProbabilityMeasure EY × (Fin d → ℝ) |
        (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
        (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤}
          (fun p => (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)⁻¹ *
            ∫⁻ y' in C, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)
          (fun p => (p.1 : Measure EY) C) := by
      funext p
      by_cases h : A_cst M p.1 p.2 ≠ 0 ∧ A_cst M p.1 p.2 ≠ ⊤
      · unfold Set.piecewise
        rw [if_pos (by exact h), A_Phi_pos M _ _ h, Measure.smul_apply, withDensity_apply _ hC,
          smul_eq_mul]
        rfl
      · unfold Set.piecewise
        rw [if_neg (by exact h), A_Phi_neg M _ _ h]
    rw [heq]
    refine Measurable.piecewise hS ((hc.inv).mul hI) ?_
    exact (Measure.measurable_coe hC).comp (measurable_subtype_coe.comp measurable_fst)
  exact hcoe.subtype_mk
theorem measurable_filter (M : Market EY d) (n : ℕ) :
    Measurable (fun p : ProbabilityMeasure EY × (Fin n → Fin d → ℝ) => M.filter p.1 n p.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hinit : Measurable (fun r : Fin (n + 1) → Fin d → ℝ => Fin.init r) :=
      measurable_pi_lambda _ (fun k => measurable_pi_apply _)
    have : Measurable (fun p : ProbabilityMeasure EY × (Fin (n + 1) → Fin d → ℝ) =>
        (M.filter p.1 n (Fin.init p.2), p.2 (Fin.last n))) :=
      (ih.comp (measurable_fst.prodMk (hinit.comp measurable_snd))).prodMk
        ((measurable_pi_apply _).comp measurable_snd)
    exact (measurable_Phi M).comp this
theorem filter_cons (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) (z : Fin d → ℝ)
    (r : Fin n → Fin d → ℝ) : M.filter ρ (n + 1) (Fin.cons z r) = M.filter (M.Phi ρ z) n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show M.Phi (M.filter ρ (n + 1) (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ))) ((Fin.cons z r : Fin (n+2) → Fin d → ℝ) (Fin.last (n + 1))) =
      M.Phi (M.filter (M.Phi ρ z) n (Fin.init r)) (r (Fin.last n))
    have h1 : (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ) : Fin (n+1) → Fin d → ℝ) = (Fin.cons z (Fin.init r) : Fin (n+1) → Fin d → ℝ) := by
      ext k : 1
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [Fin.init]
      · simp [Fin.init]
    rw [h1, ih, Fin.cons_last]
instance isProbabilityMeasure_pred (M : Market EY d) (ρ : ProbabilityMeasure EY) :
    IsProbabilityMeasure (pred M ρ) := by
  constructor
  rw [pred, Measure.bind_apply MeasurableSet.univ M.QR.measurable.aemeasurable]
  simp
theorem measurable_pred (M : Market EY d) :
    Measurable (fun ρ : ProbabilityMeasure EY => pred M ρ) :=
  (Measure.measurable_bind' M.QR.measurable).comp measurable_subtype_coe
noncomputable def predK (M : Market EY d) : Kernel (ProbabilityMeasure EY) (Fin d → ℝ) :=
  ⟨fun ρ => pred M ρ, measurable_pred M⟩
instance (M : Market EY d) : IsMarkovKernel (predK M) :=
  ⟨fun ρ => isProbabilityMeasure_pred M ρ⟩
theorem predK_apply (M : Market EY d) (ρ : ProbabilityMeasure EY) : predK M ρ = pred M ρ := rfl
theorem measurable_lintegral_pred (M : Market EY d) {α : Type*} [MeasurableSpace α]
    {F : α → (Fin d → ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {g : α → ProbabilityMeasure EY} (hg : Measurable g) :
    Measurable (fun a => ∫⁻ z, F a z ∂pred M (g a)) :=
  hF.lintegral_kernel_prod_right (κ := (predK M).comap g hg)
theorem pred_apply (M : Market EY d) (ρ : ProbabilityMeasure EY) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) : pred M ρ S = ∫⁻ y, M.QR y S ∂(ρ : Measure EY) :=
  Measure.bind_apply hS M.QR.measurable.aemeasurable
theorem ae_pred_iff (M : Market EY d) (ρ : ProbabilityMeasure EY) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) :
    (∀ᵐ z ∂pred M ρ, z ∈ S) ↔ ∀ᵐ y ∂(ρ : Measure EY), ∀ᵐ z ∂M.QR y, z ∈ S := by
  rw [ae_iff]
  have h1 : {a | ¬ a ∈ S} = Sᶜ := rfl
  rw [h1, pred_apply M ρ hS.compl,
    lintegral_eq_zero_iff (Kernel.measurable_coe M.QR hS.compl)]
  simp only [Filter.EventuallyEq, Pi.zero_apply]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun y => ?_)
  rw [ae_iff]
  rfl
theorem ae_pred_of_forall (M : Market EY d) (ρ : ProbabilityMeasure EY) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (h : ∀ y, ∀ᵐ z ∂M.QR y, z ∈ S) : ∀ᵐ z ∂pred M ρ, z ∈ S :=
  (ae_pred_iff M ρ hS).2 (Filter.Eventually.of_forall h)
theorem exists_of_ae_pred (M : Market EY d) (ρ : ProbabilityMeasure EY) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (h : ∀ᵐ z ∂pred M ρ, z ∈ S) : ∃ y, ∀ᵐ z ∂M.QR y, z ∈ S :=
  ((ae_pred_iff M ρ hS).1 h).exists
theorem lintegral_pred (M : Market EY d) (ρ : ProbabilityMeasure EY) {f : (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ z, f z ∂pred M ρ = ∫⁻ y, ∫⁻ z, f z ∂M.QR y ∂(ρ : Measure EY) :=
  Measure.lintegral_bind M.QR.measurable.aemeasurable hf.aemeasurable
theorem A_measurable_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsSFiniteKernel κ] {g : α → β → γ}
    (hg : Measurable (Function.uncurry g)) : Measurable (fun a => (κ a).map (g a)) := by
  refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
  have hga : ∀ a, Measurable (g a) := fun a => hg.comp measurable_prodMk_left
  have : (fun a => (κ a).map (g a) S) = fun a => ∫⁻ b, S.indicator 1 (g a b) ∂κ a := by
    funext a
    rw [Measure.map_apply (hga a) hS, ← lintegral_indicator_one (hga a hS)]
    rfl
  rw [this]
  exact Measurable.lintegral_kernel_prod_right (f := fun a b => S.indicator 1 (g a b))
    ((measurable_one.indicator hS).comp hg)
theorem A_measurable_snoc (n : ℕ) :
    Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      (Fin.snoc p.1 p.2 : Fin (n + 1) → Fin d → ℝ)) := by
  refine measurable_pi_lambda _ (fun k => ?_)
  induction k using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast j => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
theorem A_measurable_cons (n : ℕ) :
    Measurable (fun p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (n + 1) → Fin d → ℝ)) := by
  refine measurable_pi_lambda _ (fun k => ?_)
  induction k using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_fst
  | succ j => simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
theorem A_measurable_snoc_r (n : ℕ) (r : Fin n → Fin d → ℝ) :
    Measurable (fun w : Fin d → ℝ => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ)) :=
  (A_measurable_snoc n).comp (measurable_const.prodMk measurable_id)
theorem A_measurable_cons_z (n : ℕ) (z : Fin d → ℝ) :
    Measurable (fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ)) :=
  (A_measurable_cons n).comp (measurable_const.prodMk measurable_id)
theorem A_measurable_filter_r (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    Measurable (fun r : Fin n → Fin d → ℝ => M.filter ρ n r) :=
  (measurable_filter M n).comp (measurable_const.prodMk measurable_id)
theorem A_measurable_stepKernel (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    Measurable (fun r : Fin n → Fin d → ℝ =>
      (pred M (M.filter ρ n r)).map (fun w => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ))) :=
  A_measurable_map ((predK M).comap _ (A_measurable_filter_r M ρ n))
    (g := fun r w => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ)) (A_measurable_snoc n)
theorem A_filteredLaw_succ (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    M.filteredLaw ρ (n + 1) = (M.filteredLaw ρ n).bind (fun r =>
      (pred M (M.filter ρ n r)).map (fun w => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ))) := rfl
theorem A_lintegral_snoc (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ)
    {f : (Fin (n + 1) → Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂M.filteredLaw ρ (n + 1) =
      ∫⁻ r, ∫⁻ w, f (Fin.snoc r w) ∂pred M (M.filter ρ n r) ∂M.filteredLaw ρ n := by
  rw [A_filteredLaw_succ, Measure.lintegral_bind (A_measurable_stepKernel M ρ n).aemeasurable
    hf.aemeasurable]
  refine lintegral_congr (fun r => ?_)
  rw [lintegral_map hf (A_measurable_snoc_r n r)]
instance isProbabilityMeasure_filteredLaw (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    IsProbabilityMeasure (M.filteredLaw ρ n) := by
  induction n with
  | zero =>
    show IsProbabilityMeasure (Measure.dirac _)
    infer_instance
  | succ n ih =>
    constructor
    rw [A_filteredLaw_succ, Measure.bind_apply MeasurableSet.univ
      (A_measurable_stepKernel M ρ n).aemeasurable]
    have : ∀ r : Fin n → Fin d → ℝ, ((pred M (M.filter ρ n r)).map
        (fun w => (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ))) Set.univ = 1 := by
      intro r
      rw [Measure.map_apply (A_measurable_snoc_r n r) MeasurableSet.univ]
      simp
    simp only [this, lintegral_const, measure_univ, mul_one]
theorem measurable_filteredLaw (M : Market EY d) (n : ℕ) :
    Measurable (fun ρ : ProbabilityMeasure EY => M.filteredLaw ρ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
    let K : Kernel (ProbabilityMeasure EY) (Fin n → Fin d → ℝ) := ⟨fun ρ => M.filteredLaw ρ n, ih⟩
    have : IsMarkovKernel K := ⟨fun ρ => isProbabilityMeasure_filteredLaw M ρ n⟩
    have hval : (fun ρ => M.filteredLaw ρ (n + 1) S) = fun ρ =>
        ∫⁻ r, ∫⁻ w, S.indicator 1 (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ)
          ∂pred M (M.filter ρ n r) ∂K ρ := by
      funext ρ
      rw [← lintegral_indicator_one hS, A_lintegral_snoc M ρ n (measurable_one.indicator hS)]
      rfl
    rw [hval]
    have hin : Measurable (fun q : ProbabilityMeasure EY × (Fin n → Fin d → ℝ) =>
        ∫⁻ w, S.indicator 1 (Fin.snoc q.2 w : Fin (n + 1) → Fin d → ℝ) ∂pred M (M.filter q.1 n q.2)) := by
      refine measurable_lintegral_pred M (F := fun q w =>
        S.indicator 1 (Fin.snoc q.2 w : Fin (n + 1) → Fin d → ℝ)) ?_ (measurable_filter M n)
      exact (measurable_one.indicator hS).comp ((A_measurable_snoc n).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hin.lintegral_kernel_prod_right' (κ := K)
noncomputable def A_flK (M : Market EY d) (n : ℕ) :
    Kernel (ProbabilityMeasure EY) (Fin n → Fin d → ℝ) :=
  ⟨fun ρ => M.filteredLaw ρ n, measurable_filteredLaw M n⟩
instance (M : Market EY d) (n : ℕ) : IsMarkovKernel (A_flK M n) :=
  ⟨fun ρ => isProbabilityMeasure_filteredLaw M ρ n⟩
theorem A_measurable_Phi_z (M : Market EY d) (ρ : ProbabilityMeasure EY) :
    Measurable (fun z : Fin d → ℝ => M.Phi ρ z) :=
  (measurable_Phi M).comp (measurable_const.prodMk measurable_id)
theorem measurable_consKernel (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    Measurable (fun z : Fin d → ℝ => (M.filteredLaw (M.Phi ρ z) n).map
        (fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ))) :=
  A_measurable_map ((A_flK M n).comap _ (A_measurable_Phi_z M ρ))
    (g := fun z r => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ)) (A_measurable_cons n)
theorem A_lintegral_cons (M : Market EY d) (n : ℕ) : ∀ (ρ : ProbabilityMeasure EY)
    (f : (Fin (n + 1) → Fin d → ℝ) → ℝ≥0∞), Measurable f →
    ∫⁻ r, f r ∂M.filteredLaw ρ (n + 1) =
      ∫⁻ z, ∫⁻ r, f (Fin.cons z r) ∂M.filteredLaw (M.Phi ρ z) n ∂pred M ρ := by
  induction n with
  | zero =>
    intro ρ f hf
    rw [A_lintegral_snoc M ρ 0 hf]
    show ∫⁻ r, _ ∂Measure.dirac _ = ∫⁻ z, ∫⁻ r, _ ∂Measure.dirac _ ∂pred M ρ
    simp only [lintegral_dirac]
    refine lintegral_congr (fun w => ?_)
    congr 1
    funext k
    have : k = Fin.last 0 := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    subst this
    rfl
  | succ n ih =>
    intro ρ f hf
    have hH : Measurable (fun r : Fin (n + 1) → Fin d → ℝ =>
        ∫⁻ w, f (Fin.snoc r w) ∂pred M (M.filter ρ (n + 1) r)) :=
      measurable_lintegral_pred M (F := fun r w => f (Fin.snoc r w))
        (hf.comp (A_measurable_snoc (n + 1))) (A_measurable_filter_r M ρ (n + 1))
    rw [A_lintegral_snoc M ρ (n + 1) hf, ih ρ _ hH]
    refine lintegral_congr (fun z => ?_)
    rw [A_lintegral_snoc M (M.Phi ρ z) n (f := fun r => f (Fin.cons z r))
      (hf.comp (A_measurable_cons_z _ z))]
    refine lintegral_congr (fun r' => ?_)
    rw [filter_cons]
    refine lintegral_congr (fun w => ?_)
    rw [Fin.cons_snoc_eq_snoc_cons]
theorem filteredLaw_succ_cons (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    M.filteredLaw ρ (n + 1) =
      (pred M ρ).bind (fun z => (M.filteredLaw (M.Phi ρ z) n).map
        (fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ))) := by
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  rw [A_lintegral_cons M n ρ f hf, Measure.lintegral_bind
    (measurable_consKernel M ρ n).aemeasurable hf.aemeasurable]
  refine lintegral_congr (fun z => ?_)
  rw [lintegral_map hf (A_measurable_cons_z n z)]
theorem A_meas_qRy (M : Market EY d) (y : EY) : Measurable (M.qR y) :=
  M.measurable_qR.comp measurable_prodMk_left
theorem A_meas_qYy (M : Market EY d) (y : EY) : Measurable (M.qY y) :=
  M.measurable_qY.comp measurable_prodMk_left
theorem A_meas_qR_z (M : Market EY d) (z : Fin d → ℝ) : Measurable (fun y => M.qR y z) :=
  M.measurable_qR.comp (measurable_id.prodMk measurable_const)
theorem A_cst_eq (M : Market EY d) (ρ : ProbabilityMeasure EY) (z : Fin d → ℝ) :
    A_cst M ρ z = ∫⁻ y, M.qR y z ∂(ρ : Measure EY) := by
  have := M.sigmaFinite_nu
  unfold A_cst
  have hm : Measurable (fun p : EY × EY => M.qR p.2 z * M.qY p.2 p.1) :=
    ((A_meas_qR_z M z).comp measurable_snd).mul (M.measurable_qY.comp measurable_swap)
  rw [lintegral_lintegral_swap (by exact hm.aemeasurable)]
  refine lintegral_congr (fun y => ?_)
  rw [lintegral_const_mul _ (A_meas_qYy M y)]
  have h1 : ∫⁻ y', M.qY y y' ∂M.nu = 1 := by
    have h2 := congrArg (fun μ : Measure EY => μ Set.univ) (M.QY_eq y)
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    exact h2.symm
  rw [h1, mul_one]
theorem A_measurable_cst (M : Market EY d) (ρ : ProbabilityMeasure EY) :
    Measurable (fun z => A_cst M ρ z) := by
  have : (fun z => A_cst M ρ z) = fun z => ∫⁻ y, M.qR y z ∂(ρ : Measure EY) := by
    funext z; exact A_cst_eq M ρ z
  rw [this]
  exact (M.measurable_qR.comp measurable_swap).lintegral_prod_right'
theorem A_QR_univ (M : Market EY d) (y : EY) : ∫⁻ z, M.qR y z ∂M.lam = 1 := by
  have h2 := congrArg (fun μ : Measure (Fin d → ℝ) => μ Set.univ) (M.QR_eq y)
  simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  exact h2.symm
theorem A_ae_cst_lt_top (M : Market EY d) (ρ : ProbabilityMeasure EY) :
    ∀ᵐ z ∂M.lam, A_cst M ρ z < ⊤ := by
  have := M.sigmaFinite_lam
  refine ae_lt_top (A_measurable_cst M ρ) ?_
  have : ∫⁻ z, A_cst M ρ z ∂M.lam = 1 := by
    simp_rw [A_cst_eq]
    rw [lintegral_lintegral_swap (by exact (M.measurable_qR.comp measurable_swap).aemeasurable)]
    simp [A_QR_univ]
  rw [this]; exact ENNReal.one_ne_top
noncomputable def A_postK (M : Market EY d) (ρ : ProbabilityMeasure EY) : Kernel (Fin d → ℝ) EY :=
  ⟨fun z => (M.Phi ρ z : Measure EY), measurable_subtype_coe.comp (A_measurable_Phi_z M ρ)⟩
instance (M : Market EY d) (ρ : ProbabilityMeasure EY) : IsMarkovKernel (A_postK M ρ) :=
  ⟨fun z => (M.Phi ρ z).2⟩
theorem A_bayes (M : Market EY d) (ρ : ProbabilityMeasure EY)
    {h : (Fin d → ℝ) × EY → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, ∫⁻ q, h q ∂(M.QR y).prod (M.QY y) ∂(ρ : Measure EY) =
      ∫⁻ z, ∫⁻ y', h (z, y') ∂(M.Phi ρ z : Measure EY) ∂pred M ρ := by
  have := M.sigmaFinite_lam
  have := M.sigmaFinite_nu
  have hF : Measurable (fun p : (EY × (Fin d → ℝ)) × EY =>
      M.qR p.1.1 p.1.2 * M.qY p.1.1 p.2 * h (p.1.2, p.2)) :=
    ((M.measurable_qR.comp measurable_fst).mul
      (M.measurable_qY.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
      (hh.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hL : ∀ y, ∫⁻ q, h q ∂(M.QR y).prod (M.QY y) =
      ∫⁻ z, ∫⁻ y', M.qR y z * M.qY y y' * h (z, y') ∂M.nu ∂M.lam := by
    intro y
    rw [lintegral_prod _ hh.aemeasurable, M.QR_eq y,
      lintegral_withDensity_eq_lintegral_mul _ (A_meas_qRy M y)
        (hh.lintegral_prod_right' (ν := M.QY y))]
    refine lintegral_congr (fun z => ?_)
    simp only [Pi.mul_apply]
    rw [M.QY_eq y, lintegral_withDensity_eq_lintegral_mul _
      (A_meas_qYy M y) (show Measurable (fun y' => h (z, y')) from hh.comp measurable_prodMk_left),
      ← lintegral_const_mul _ ((A_meas_qYy M y).mul
        (show Measurable (fun y' => h (z, y')) from hh.comp measurable_prodMk_left))]
    refine lintegral_congr (fun y' => ?_)
    simp only [Pi.mul_apply]
    ring
  simp_rw [hL]
  rw [lintegral_lintegral_swap (by exact hF.lintegral_prod_right'.aemeasurable)]
  have hL2 : ∀ z, ∫⁻ y, ∫⁻ y', M.qR y z * M.qY y y' * h (z, y') ∂M.nu ∂(ρ : Measure EY) =
      ∫⁻ y', (∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY)) * h (z, y') ∂M.nu := by
    intro z
    have hm : Measurable (fun p : EY × EY => M.qR p.1 z * M.qY p.1 p.2 * h (z, p.2)) :=
      (((A_meas_qR_z M z).comp measurable_fst).mul M.measurable_qY).mul
        (hh.comp (measurable_const.prodMk measurable_snd))
    rw [lintegral_lintegral_swap (by exact hm.aemeasurable)]
    refine lintegral_congr (fun y' => ?_)
    rw [lintegral_mul_const _ (show Measurable (fun y => M.qR y z * M.qY y y') from
      (A_meas_qR_z M z).mul (M.measurable_qY.comp (measurable_id.prodMk measurable_const)))]
  simp_rw [hL2]
  have hΨ : Measurable (fun z => ∫⁻ y', h (z, y') ∂(M.Phi ρ z : Measure EY)) :=
    Measurable.lintegral_kernel_prod_right (κ := A_postK M ρ) (f := fun z y' => h (z, y')) hh
  rw [lintegral_pred M ρ hΨ]
  have hR : ∀ y, ∫⁻ z, ∫⁻ y', h (z, y') ∂(M.Phi ρ z : Measure EY) ∂M.QR y =
      ∫⁻ z, M.qR y z * ∫⁻ y', h (z, y') ∂(M.Phi ρ z : Measure EY) ∂M.lam := by
    intro y
    rw [M.QR_eq y, lintegral_withDensity_eq_lintegral_mul _ (A_meas_qRy M y) hΨ]
    rfl
  simp_rw [hR]
  conv_rhs => rw [lintegral_lintegral_swap (by
    exact (M.measurable_qR.mul (hΨ.comp measurable_snd)).aemeasurable)]
  refine lintegral_congr_ae ?_
  filter_upwards [A_ae_cst_lt_top M ρ] with z hz
  rw [lintegral_mul_const _ (A_meas_qR_z M z), ← A_cst_eq]
  have hGm : Measurable (fun y' => ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY)) :=
    (((A_meas_qR_z M z).comp measurable_snd).mul (M.measurable_qY.comp measurable_swap)
      ).lintegral_prod_right'
  by_cases h0 : A_cst M ρ z = 0
  · rw [h0, zero_mul]
    have hG0 : ∀ᵐ y' ∂M.nu, ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) = 0 := by
      have := (lintegral_eq_zero_iff hGm).1 (by unfold A_cst at h0; exact h0)
      exact this
    rw [lintegral_congr_ae (g := fun _ => 0) (by
      filter_upwards [hG0] with y' hy'
      rw [hy', zero_mul])]
    simp
  · have hpos : A_cst M ρ z ≠ 0 ∧ A_cst M ρ z ≠ ⊤ := ⟨h0, hz.ne⟩
    rw [A_Phi_pos M ρ z hpos, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ hGm
        (show Measurable (fun y' => h (z, y')) from hh.comp measurable_prodMk_left)]
    rw [smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hpos.1 hpos.2, one_mul]
    rfl
noncomputable def A_filterK (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    Kernel (Fin n → Fin d → ℝ) EY :=
  ⟨fun r => (M.filter ρ n r : Measure EY), measurable_subtype_coe.comp (A_measurable_filter_r M ρ n)⟩
instance (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) : IsMarkovKernel (A_filterK M ρ n) :=
  ⟨fun r => (M.filter ρ n r).2⟩
noncomputable def A_QQK (M : Market EY d) (n : ℕ) :
    Kernel ((Fin n → Fin d → ℝ) × EY) ((Fin d → ℝ) × EY) :=
  (M.QR ×ₖ M.QY).comap Prod.snd measurable_snd
instance (M : Market EY d) (n : ℕ) : IsMarkovKernel (A_QQK M n) := by
  unfold A_QQK; infer_instance
theorem A_QQK_apply (M : Market EY d) (n : ℕ) (p : (Fin n → Fin d → ℝ) × EY) :
    A_QQK M n p = (M.QR p.2).prod (M.QY p.2) := by
  simp [A_QQK, Kernel.prod_apply]
theorem A_lintegral_joint (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    ∀ (f : (Fin n → Fin d → ℝ) × EY → ℝ≥0∞), Measurable f →
    ∫⁻ p, f p ∂M.jointLaw ρ n =
      ∫⁻ r, ∫⁻ y, f (r, y) ∂(M.filter ρ n r : Measure EY) ∂M.filteredLaw ρ n := by
  induction n with
  | zero =>
    intro f hf
    show ∫⁻ p, f p ∂(ρ : Measure EY).map _ = ∫⁻ r, _ ∂Measure.dirac _
    rw [lintegral_map hf (show Measurable (fun y : EY => ((fun k : Fin 0 => k.elim0 : Fin 0 → Fin d → ℝ), y))
      from measurable_const.prodMk measurable_id), lintegral_dirac]
    rfl
  | succ n ih =>
    intro f hf
    have hg : Measurable (fun pq : ((Fin n → Fin d → ℝ) × EY) × ((Fin d → ℝ) × EY) =>
        ((Fin.snoc pq.1.1 pq.2.1 : Fin (n + 1) → Fin d → ℝ), pq.2.2)) :=
      ((A_measurable_snoc n).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
    have hκ : Measurable (fun p : (Fin n → Fin d → ℝ) × EY =>
        ((M.QR p.2).prod (M.QY p.2)).map
          (fun q => ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2))) := by
      have := A_measurable_map (A_QQK M n)
        (g := fun p q => ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2)) hg
      simp only [A_QQK_apply] at this
      exact this
    have hF : Measurable (fun p : (Fin n → Fin d → ℝ) × EY =>
        ∫⁻ q, f ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2) ∂(M.QR p.2).prod (M.QY p.2)) := by
      have := Measurable.lintegral_kernel_prod_right (κ := A_QQK M n)
        (f := fun p q => f ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2)) (hf.comp hg)
      simp only [A_QQK_apply] at this
      exact this
    show ∫⁻ p, f p ∂(M.jointLaw ρ n).bind _ = _
    rw [Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
    have h1 : ∀ p : (Fin n → Fin d → ℝ) × EY, ∫⁻ x, f x ∂((M.QR p.2).prod (M.QY p.2)).map
          (fun q => ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2)) =
        ∫⁻ q, f ((Fin.snoc p.1 q.1 : Fin (n + 1) → Fin d → ℝ), q.2) ∂(M.QR p.2).prod (M.QY p.2) := by
      intro p
      exact lintegral_map hf (hg.comp measurable_prodMk_left)
    simp_rw [h1]
    rw [ih _ hF]
    have hG : Measurable (fun r' : Fin (n + 1) → Fin d → ℝ =>
        ∫⁻ y, f (r', y) ∂(M.filter ρ (n + 1) r' : Measure EY)) :=
      Measurable.lintegral_kernel_prod_right (κ := A_filterK M ρ (n + 1))
        (f := fun r' y => f (r', y)) hf
    rw [A_lintegral_snoc M ρ n hG]
    refine lintegral_congr (fun r => ?_)
    rw [A_bayes M (M.filter ρ n r) (h := fun q => f ((Fin.snoc r q.1 : Fin (n + 1) → Fin d → ℝ), q.2))
      (hf.comp ((A_measurable_snoc n |>.comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd))]
    refine lintegral_congr (fun w => ?_)
    have : M.filter ρ (n + 1) (Fin.snoc r w) = M.Phi (M.filter ρ n r) w := by
      show M.Phi (M.filter ρ n (Fin.init (Fin.snoc r w : Fin (n + 1) → Fin d → ℝ)))
        ((Fin.snoc r w : Fin (n + 1) → Fin d → ℝ) (Fin.last n)) = _
      rw [Fin.init_snoc, Fin.snoc_last]
    rw [this]
theorem returnLaw_eq_filteredLaw (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    M.returnLaw ρ n = M.filteredLaw ρ n := by
  refine Measure.ext_of_lintegral _ (fun g hg => ?_)
  show ∫⁻ r, g r ∂(M.jointLaw ρ n).map Prod.fst = _
  rw [lintegral_map hg measurable_fst, A_lintegral_joint M ρ n (fun p => g p.1) (hg.comp measurable_fst)]
  refine lintegral_congr (fun r => ?_)
  simp
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace BauerleRiederMDP.PartialObs.TW
open BauerleRiederMDP.RegimeSwitching (eint)
section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
theorem B_toENNReal_sub_neg (c : EReal) :
    ((c.toENNReal : ℝ≥0∞) : EReal) - (((-c).toENNReal : ℝ≥0∞) : EReal) = c := by
  rw [EReal.coe_toENNReal_eq_max, EReal.coe_toENNReal_eq_max]
  rcases le_total 0 c with h | h
  · rw [max_eq_right h, max_eq_left (by simpa using h)]
    simp
  · rw [max_eq_left h, max_eq_right (by simpa using h)]
    simp
theorem B_coe_add_sub_coe_add (P Q m : ℝ≥0∞) (hm : m ≠ ⊤) :
    ((P + m : ℝ≥0∞) : EReal) - ((Q + m : ℝ≥0∞) : EReal) = (P : EReal) - (Q : EReal) := by
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add, ← EReal.coe_ennreal_toReal hm,
    EReal.add_sub_add_comm (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)),
    EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _), add_zero]
theorem B_measurable_sub {f g : Ω → EReal} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => f ω - g ω) := by
  have : (fun ω => f ω - g ω) = fun ω => f ω + -g ω := by
    funext ω; exact sub_eq_add_neg _ _
  rw [this]
  exact hf.add hg.neg
theorem eint_mono_ae {μ : Measure Ω} {f g : Ω → EReal} (h : ∀ᵐ ω ∂μ, f ω ≤ g ω) :
    eint μ f ≤ eint μ g := by
  unfold eint
  apply EReal.sub_le_sub
  · exact_mod_cast lintegral_mono_ae (h.mono fun ω hω => EReal.toENNReal_le_toENNReal hω)
  · exact_mod_cast lintegral_mono_ae
      (h.mono fun ω hω => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hω))
theorem eint_congr_ae {μ : Measure Ω} {f g : Ω → EReal} (h : ∀ᵐ ω ∂μ, f ω = g ω) :
    eint μ f = eint μ g :=
  le_antisymm (eint_mono_ae (h.mono fun _ h => h.le)) (eint_mono_ae (h.mono fun _ h => h.ge))
theorem eint_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : EReal) :
    eint μ (fun _ => c) = c := by
  unfold eint
  simp only [lintegral_const, measure_univ, mul_one]
  exact B_toENNReal_sub_neg c
theorem eint_dirac [MeasurableSingletonClass Ω] (f : Ω → EReal) (ω : Ω) :
    eint (Measure.dirac ω) f = f ω := by
  unfold eint
  rw [lintegral_dirac, lintegral_dirac]
  exact B_toENNReal_sub_neg _
theorem eint_map (μ : Measure Ω) {g : Ω → Ω'} (hg : Measurable g) {f : Ω' → EReal}
    (hf : Measurable f) : eint (μ.map g) f = eint μ (fun ω => f (g ω)) := by
  unfold eint
  rw [lintegral_map hf.ereal_toENNReal hg,
    lintegral_map (f := fun ω' => (-f ω').toENNReal) hf.neg.ereal_toENNReal hg]
theorem eint_le_lintegral_pos (μ : Measure Ω) (f : Ω → EReal) :
    eint μ f ≤ ((∫⁻ ω, (f ω).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  unfold eint
  calc _ ≤ ((∫⁻ ω, (f ω).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((0 : ℝ≥0∞) : EReal) :=
        EReal.sub_le_sub le_rfl (by exact_mod_cast (bot_le : (⊥ : ℝ≥0∞) ≤ _))
    _ = _ := by simp
theorem eint_ne_top {μ : Measure Ω} {f : Ω → EReal} (h : ∫⁻ ω, (f ω).toENNReal ∂μ ≠ ⊤) :
    eint μ f ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (eint_le_lintegral_pos μ f)
  simpa using h
theorem eint_bind (μ : Measure Ω) {κ : Ω → Measure Ω'} (hκ : Measurable κ) {f : Ω' → EReal}
    (hf : Measurable f) (hfin : ∫⁻ ω', (f ω').toENNReal ∂(μ.bind κ) ≠ ⊤) :
    eint (μ.bind κ) f = eint μ (fun ω => eint (κ ω) f) := by
  have hf1 : Measurable fun ω' => (f ω').toENNReal := hf.ereal_toENNReal
  have hf2 : Measurable fun ω' => (-f ω').toENNReal := hf.neg.ereal_toENNReal
  set a : Ω → ℝ≥0∞ := fun ω => ∫⁻ ω', (f ω').toENNReal ∂κ ω with ha_def
  set b : Ω → ℝ≥0∞ := fun ω => ∫⁻ ω', (-f ω').toENNReal ∂κ ω with hb_def
  have ha : Measurable a := (Measure.measurable_lintegral hf1).comp hκ
  have hb : Measurable b := (Measure.measurable_lintegral hf2).comp hκ
  have h1 : ∫⁻ ω', (f ω').toENNReal ∂(μ.bind κ) = ∫⁻ ω, a ω ∂μ :=
    Measure.lintegral_bind hκ.aemeasurable hf1.aemeasurable
  have h2 : ∫⁻ ω', (-f ω').toENNReal ∂(μ.bind κ) = ∫⁻ ω, b ω ∂μ :=
    Measure.lintegral_bind hκ.aemeasurable hf2.aemeasurable
  have hafin : ∫⁻ ω, a ω ∂μ ≠ ⊤ := h1 ▸ hfin
  have hae : ∀ᵐ ω ∂μ, a ω ≠ ⊤ := (ae_lt_top ha hafin).mono fun ω h => h.ne
  have e1 : ∀ ω, ((a ω : EReal) - (b ω : EReal)).toENNReal = a ω - b ω := fun ω => by
    rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.toENNReal_coe,
      EReal.toENNReal_coe]
  have e2 : ∀ᵐ ω ∂μ, (-((a ω : EReal) - (b ω : EReal))).toENNReal = b ω - a ω :=
    hae.mono fun ω h => by
      rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _)) (Or.inl (by simpa using h)),
        add_comm, ← sub_eq_add_neg, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
        EReal.toENNReal_coe, EReal.toENNReal_coe]
  show ((∫⁻ ω', (f ω').toENNReal ∂(μ.bind κ) : ℝ≥0∞) : EReal) -
      ((∫⁻ ω', (-f ω').toENNReal ∂(μ.bind κ) : ℝ≥0∞) : EReal) =
    ((∫⁻ ω, ((a ω : EReal) - (b ω : EReal)).toENNReal ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ ω, (-((a ω : EReal) - (b ω : EReal))).toENNReal ∂μ : ℝ≥0∞) : EReal)
  rw [h1, h2, lintegral_congr (fun ω => e1 ω), lintegral_congr_ae e2]
  have hmin : Measurable fun ω => min (a ω) (b ω) := ha.min hb
  have hA : ∫⁻ ω, a ω ∂μ = ∫⁻ ω, (a ω - b ω) ∂μ + ∫⁻ ω, min (a ω) (b ω) ∂μ := by
    rw [← lintegral_add_right _ hmin]
    exact lintegral_congr fun ω => (tsub_add_min).symm
  have hB : ∫⁻ ω, b ω ∂μ = ∫⁻ ω, (b ω - a ω) ∂μ + ∫⁻ ω, min (a ω) (b ω) ∂μ := by
    rw [← lintegral_add_right _ hmin]
    exact lintegral_congr fun ω => by rw [min_comm]; exact (tsub_add_min).symm
  have hm : ∫⁻ ω, min (a ω) (b ω) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hafin (lintegral_mono fun ω => min_le_left _ _)
  rw [hA, hB, B_coe_add_sub_coe_add _ _ _ hm]
theorem measurable_eint_kernel (κ : Kernel Ω Ω') [IsSFiniteKernel κ] {F : Ω → Ω' → EReal}
    (hF : Measurable (Function.uncurry F)) : Measurable (fun ω => eint (κ ω) (F ω)) := by
  unfold eint
  have h1 : Measurable (Function.uncurry fun ω ω' => (F ω ω').toENNReal) :=
    hF.ereal_toENNReal
  have h2 : Measurable (Function.uncurry fun ω ω' => (-F ω ω').toENNReal) :=
    hF.neg.ereal_toENNReal
  exact B_measurable_sub (h1.lintegral_kernel_prod_right).coe_ereal_ennreal
    (h2.lintegral_kernel_prod_right).coe_ereal_ennreal
open Classical in
theorem eint_coe_eq (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hpos : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≠ ⊤) :
    eint μ (fun ω => ((f ω : ℝ) : EReal)) =
      if Integrable f μ then (((∫ ω, f ω ∂μ : ℝ)) : EReal) else ⊥ := by
  have e2 : ∀ ω, (-((f ω : ℝ) : EReal)).toENNReal = ENNReal.ofReal (-f ω) := fun ω => by
    rw [← EReal.coe_neg]; rfl
  unfold eint
  simp only [EReal.real_coe_toENNReal, e2]
  split_ifs with hint
  · have hneg : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top hint.2.ne (lintegral_mono fun ω => ?_)
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, EReal.coe_sub,
      EReal.coe_ennreal_toReal hpos, EReal.coe_ennreal_toReal hneg]
  · have hneg : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ = ⊤ := by
      by_contra hneg
      apply hint
      refine ⟨hf, ?_⟩
      show ∫⁻ ω, ‖f ω‖ₑ ∂μ < ⊤
      calc ∫⁻ ω, ‖f ω‖ₑ ∂μ ≤ ∫⁻ ω, (ENNReal.ofReal (f ω) + ENNReal.ofReal (-f ω)) ∂μ := by
            refine lintegral_mono fun ω => ?_
            rw [Real.enorm_eq_ofReal_abs]
            rcases le_total 0 (f ω) with h | h
            · rw [abs_of_nonneg h]; exact le_self_add
            · rw [abs_of_nonpos h]; exact le_add_self
        _ = ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ :=
            lintegral_add_left' hf.aemeasurable.ennreal_ofReal _
        _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hpos, lt_top_iff_ne_top.2 hneg⟩
    rw [hneg, EReal.coe_ennreal_top, EReal.sub_top]
theorem eint_limsup_le (μ : Measure Ω) {f : ℕ → Ω → EReal} {g : Ω → EReal} {h : Ω → ℝ}
    (hfm : ∀ k, Measurable (f k)) (hgm : Measurable g)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 (g ω)))
    (hbd : ∀ k, ∀ᵐ ω ∂μ, f k ω ≤ ((h ω : ℝ) : EReal)) (hint : Integrable h μ) :
    limsup (fun k => eint μ (f k)) atTop ≤ eint μ g := by
  set P : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, (f k ω).toENNReal ∂μ with hP
  set N : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, (-f k ω).toENNReal ∂μ with hN
  have hPlim : Tendsto P atTop (𝓝 (∫⁻ ω, (g ω).toENNReal ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun ω => ENNReal.ofReal (h ω))
      (fun k => (hfm k).ereal_toENNReal) (fun k => (hbd k).mono fun ω hω => ?_)
      hint.lintegral_lt_top.ne (hlim.mono fun ω hω => ?_)
    · exact (EReal.toENNReal_le_toENNReal hω).trans (by simp)
    · exact (EReal.continuous_toENNReal.tendsto _).comp hω
  have hNle : ∫⁻ ω, (-g ω).toENNReal ∂μ ≤ liminf N atTop := by
    calc ∫⁻ ω, (-g ω).toENNReal ∂μ = ∫⁻ ω, liminf (fun k => (-f k ω).toENNReal) atTop ∂μ := by
          refine lintegral_congr_ae (hlim.mono fun ω hω => ?_)
          exact (((EReal.continuous_toENNReal.comp continuous_neg).tendsto _).comp hω).liminf_eq.symm
      _ ≤ liminf N atTop := lintegral_liminf_le fun k => (hfm k).neg.ereal_toENNReal
  have hPfin : ∫⁻ ω, (g ω).toENNReal ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne ?_
    refine le_of_tendsto' hPlim fun k => lintegral_mono_ae ((hbd k).mono fun ω hω => ?_)
    exact (EReal.toENNReal_le_toENNReal hω).trans (by simp)
  have hu : Tendsto (fun k => ((P k : ℝ≥0∞) : EReal)) atTop
      (𝓝 ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal)) :=
    (continuous_coe_ennreal_ereal.tendsto _).comp hPlim
  have hcoeN : ((liminf N atTop : ℝ≥0∞) : EReal) = liminf (fun k => ((N k : ℝ≥0∞) : EReal)) atTop :=
    Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => (x : EReal))
      (fun a b hab => EReal.coe_ennreal_le_coe_ennreal_iff.2 hab) N
      continuous_coe_ennreal_ereal.continuousAt
  have hsplit : (fun k => eint μ (f k)) =
      (fun k => ((P k : ℝ≥0∞) : EReal)) + (fun k => -((N k : ℝ≥0∞) : EReal)) := by
    funext k; exact sub_eq_add_neg _ _
  rw [hsplit]
  have hlu : limsup (fun k => ((P k : ℝ≥0∞) : EReal)) atTop =
      ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal) := hu.limsup_eq
  have hfinE : ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal) ≠ ⊤ := by simpa using hPfin
  have hbotE : ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal) ≠ ⊥ := EReal.coe_ennreal_ne_bot _
  refine (EReal.limsup_add_le (Or.inl (hlu ▸ hbotE)) (Or.inl (hlu ▸ hfinE))).trans ?_
  rw [hlu]
  show _ + limsup (-fun k => ((N k : ℝ≥0∞) : EReal)) atTop ≤ _
  rw [EReal.limsup_neg, ← hcoeN]
  unfold eint
  rw [sub_eq_add_neg]
  gcongr
  exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hNle)
theorem eint_tendsto_of_antitone (μ : Measure Ω) {f : ℕ → Ω → EReal} {g : Ω → EReal}
    (hfm : ∀ k, Measurable (f k))
    (hanti : ∀ᵐ ω ∂μ, Antitone (fun k => f k ω))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 (g ω)))
    (hfin : ∫⁻ ω, (f 0 ω).toENNReal ∂μ ≠ ⊤) :
    Tendsto (fun k => eint μ (f k)) atTop (𝓝 (eint μ g)) := by
  have hPlim : Tendsto (fun k => ∫⁻ ω, (f k ω).toENNReal ∂μ) atTop
      (𝓝 (∫⁻ ω, (g ω).toENNReal ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun ω => (f 0 ω).toENNReal)
      (fun k => (hfm k).ereal_toENNReal) (fun k => hanti.mono fun ω hω => ?_)
      hfin (hlim.mono fun ω hω => ?_)
    · exact EReal.toENNReal_le_toENNReal (hω (Nat.zero_le k))
    · exact (EReal.continuous_toENNReal.tendsto _).comp hω
  have hNlim : Tendsto (fun k => ∫⁻ ω, (-f k ω).toENNReal ∂μ) atTop
      (𝓝 (∫⁻ ω, (-g ω).toENNReal ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun k => (hfm k).neg.ereal_toENNReal.aemeasurable) (hanti.mono fun ω hω => ?_)
      (hlim.mono fun ω hω => ?_)
    · intro a b hab
      exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hω hab))
    · exact ((EReal.continuous_toENNReal.comp continuous_neg).tendsto _).comp hω
  have hPfin : ∫⁻ ω, (g ω).toENNReal ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin ?_
    refine le_of_tendsto' hPlim fun k => ?_
    exact lintegral_mono_ae (hanti.mono fun ω hω => EReal.toENNReal_le_toENNReal (hω (Nat.zero_le k)))
  have hu := (continuous_coe_ennreal_ereal.tendsto _).comp hPlim
  have hv := ((continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp hNlim))
  have hc := (EReal.continuousAt_add (p := (((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal),
      -(((∫⁻ ω, (-g ω).toENNReal ∂μ : ℝ≥0∞) : EReal))))
    (Or.inl (by simpa using hPfin)) (Or.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp
    (hu.prodMk_nhds hv)
  unfold eint
  simp only [sub_eq_add_neg]
  exact hc
theorem eint_lt_of_lt (μ : Measure Ω) {f g : Ω → EReal} (hfm : Measurable f) (hgm : Measurable g)
    (hle : ∀ᵐ ω ∂μ, f ω ≤ g ω) (hlt : μ {ω | f ω < g ω} ≠ 0) (hf : eint μ f ≠ ⊥)
    (hg : ∫⁻ ω, (g ω).toENNReal ∂μ ≠ ⊤) : eint μ f < eint μ g := by
  have hNf : ∫⁻ ω, (-f ω).toENNReal ∂μ ≠ ⊤ := by
    intro h
    apply hf
    unfold eint
    rw [h, EReal.coe_ennreal_top, EReal.sub_top]
  have hPf : ∫⁻ ω, (f ω).toENNReal ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hg (lintegral_mono_ae (hle.mono fun ω h => EReal.toENNReal_le_toENNReal h))
  have hNg : ∫⁻ ω, (-g ω).toENNReal ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hNf (lintegral_mono_ae (hle.mono fun ω h =>
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h)))
  have fin : ∀ {u : Ω → EReal}, Measurable u → ∫⁻ ω, (u ω).toENNReal ∂μ ≠ ⊤ →
      ∫⁻ ω, (-u ω).toENNReal ∂μ ≠ ⊤ → ∀ᵐ ω ∂μ, u ω ≠ ⊤ ∧ u ω ≠ ⊥ := by
    intro u hu h1 h2
    filter_upwards [ae_lt_top hu.ereal_toENNReal h1, ae_lt_top hu.neg.ereal_toENNReal h2]
      with ω a b
    exact ⟨fun h => by simp [h] at a, fun h => by simp [h] at b⟩
  have hfe := fin hfm hPf hNf
  have hge := fin hgm hg hNg
  set F : Ω → ℝ := fun ω => (f ω).toReal
  set G : Ω → ℝ := fun ω => (g ω).toReal
  have hFm : Measurable F := hfm.ereal_toReal
  have hGm : Measurable G := hgm.ereal_toReal
  have pe : ∀ {u : Ω → EReal}, (∀ᵐ ω ∂μ, u ω ≠ ⊤ ∧ u ω ≠ ⊥) →
      (∫⁻ ω, (u ω).toENNReal ∂μ = ∫⁻ ω, ENNReal.ofReal (u ω).toReal ∂μ) ∧
      (∫⁻ ω, (-u ω).toENNReal ∂μ = ∫⁻ ω, ENNReal.ofReal (-(u ω).toReal) ∂μ) := by
    intro u hu
    refine ⟨lintegral_congr_ae (hu.mono fun ω h => EReal.toENNReal_of_ne_top h.1),
      lintegral_congr_ae (hu.mono fun ω h => ?_)⟩
    show (-u ω).toENNReal = ENNReal.ofReal (-(u ω).toReal)
    rw [EReal.toENNReal_of_ne_top (x := -u ω) (by simpa using h.2), EReal.toReal_neg_eq]
  obtain ⟨pF, nF⟩ := pe hfe
  obtain ⟨pG, nG⟩ := pe hge
  have posF : ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≠ ⊤ := pF ▸ hPf
  have posG : ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ ≠ ⊤ := pG ▸ hg
  have negF : ∫⁻ ω, ENNReal.ofReal (-F ω) ∂μ ≠ ⊤ := nF ▸ hNf
  have negG : ∫⁻ ω, ENNReal.ofReal (-G ω) ∂μ ≠ ⊤ := nG ▸ hNg
  have intg : ∀ {H : Ω → ℝ}, Measurable H → ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ ≠ ⊤ →
      ∫⁻ ω, ENNReal.ofReal (-H ω) ∂μ ≠ ⊤ → Integrable H μ := by
    intro H hH h1 h2
    refine ⟨hH.aestronglyMeasurable, ?_⟩
    show ∫⁻ ω, ‖H ω‖ₑ ∂μ < ⊤
    calc ∫⁻ ω, ‖H ω‖ₑ ∂μ ≤ ∫⁻ ω, (ENNReal.ofReal (H ω) + ENNReal.ofReal (-H ω)) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [Real.enorm_eq_ofReal_abs]
          rcases le_total 0 (H ω) with h | h
          · rw [abs_of_nonneg h]; exact le_self_add
          · rw [abs_of_nonpos h]; exact le_add_self
      _ = ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ + ∫⁻ ω, ENNReal.ofReal (-H ω) ∂μ :=
          lintegral_add_left' hH.ennreal_ofReal.aemeasurable _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 h1, lt_top_iff_ne_top.2 h2⟩
  have iF := intg hFm posF negF
  have iG := intg hGm posG negG
  have eF : eint μ f = ((∫ ω, F ω ∂μ : ℝ) : EReal) := by
    unfold eint
    rw [pF, nF, integral_eq_lintegral_pos_part_sub_lintegral_neg_part iF, EReal.coe_sub,
      EReal.coe_ennreal_toReal posF, EReal.coe_ennreal_toReal negF]
  have eG : eint μ g = ((∫ ω, G ω ∂μ : ℝ) : EReal) := by
    unfold eint
    rw [pG, nG, integral_eq_lintegral_pos_part_sub_lintegral_neg_part iG, EReal.coe_sub,
      EReal.coe_ennreal_toReal posG, EReal.coe_ennreal_toReal negG]
  rw [eF, eG, EReal.coe_lt_coe_iff, ← sub_pos, ← integral_sub iG iF,
    integral_pos_iff_support_of_nonneg_ae]
  · refine pos_iff_ne_zero.2 (fun h0 => hlt (measure_mono_null_ae ?_ h0))
    filter_upwards [hfe, hge] with ω a b hω
    replace hω : f ω < g ω := hω
    show (G ω - F ω) ≠ 0
    rw [ne_eq, sub_eq_zero]
    intro hc
    rw [← EReal.coe_toReal a.1 a.2, ← EReal.coe_toReal b.1 b.2] at hω
    simp only [F, G] at hc
    rw [hc] at hω
    exact lt_irrefl _ hω
  · filter_upwards [hle, hfe, hge] with ω h a b
    simp only [Pi.zero_apply, sub_nonneg, F, G]
    exact EReal.toReal_le_toReal h a.2 b.1
  · exact iG.sub iF
end
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ} {M : Market EY d} {i : ℝ} {domU : Set ℝ}
  {U : ℝ → ℝ}
theorem C_one_add_pos (hH : Hyp M i domU U) : 0 < 1 + i := by linarith [hH.hi]
theorem C_pos_mem (hH : Hyp M i domU U) {x : ℝ} (hx : 0 < x) : x ∈ domU := by
  rcases hH.hdomU with h | h <;> rw [h]
  · exact Set.mem_Ici.2 hx.le
  · exact hx
theorem C_mem_of_le (hH : Hyp M i domU U) {x y : ℝ} (hx : x ∈ domU) (hxy : x ≤ y) : y ∈ domU := by
  rcases hH.hdomU with h | h <;> rw [h] at hx ⊢
  · exact le_trans hx hxy
  · exact lt_of_lt_of_le hx hxy
theorem C_convex (hH : Hyp M i domU U) : Convex ℝ domU := by
  rcases hH.hdomU with h | h <;> rw [h]
  · exact convex_Ici 0
  · exact convex_Ioi 0
theorem C_mul_mem_iff (hH : Hyp M i domU U) {u c : ℝ} (hc : 0 < c) : c * u ∈ domU ↔ u ∈ domU := by
  rcases hH.hdomU with h | h <;> rw [h]
  · simp only [Set.mem_Ici]; exact mul_nonneg_iff_of_pos_left hc
  · simp only [Set.mem_Ioi]; exact mul_pos_iff_of_pos_left hc
theorem C_nonempty (M : Market EY d) : Nonempty EY :=
  nonempty_of_isProbabilityMeasure (M.Q0 : Measure EY)
theorem C_cont_dot_right (a : Fin d → ℝ) : Continuous (fun z : Fin d → ℝ => a ⬝ᵥ z) := by
  simp only [dotProduct]; fun_prop
theorem C_cont_dot_left (z : Fin d → ℝ) : Continuous (fun a : Fin d → ℝ => a ⬝ᵥ z) := by
  simp only [dotProduct]; fun_prop
theorem C_ae_closed (hH : Hyp M i domU U) {F : Set (Fin d → ℝ)} (hF : IsClosed F) {y : EY}
    (h : ∀ᵐ z ∂M.QR y, z ∈ F) (y' : EY) : ∀ᵐ z ∂M.QR y', z ∈ F := by
  rw [ae_iff] at h ⊢
  exact (hH.hFM.support_indep y y' F hF).1 h
theorem C_NA_strict (hH : Hyp M i domU U) (y : EY) (b : Fin d → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ z ∂M.QR y, c ≤ b ⬝ᵥ z) : False := by
  have h0 : ∀ᵐ z ∂M.QR y, 0 ≤ b ⬝ᵥ z := h.mono fun z hz => le_trans hc.le hz
  have h1 := hH.hFM.noArbitrage y b h0
  obtain ⟨z, hz1, hz2⟩ := (h.and h1).exists
  linarith
theorem measurableSet_domU (hH : Hyp M i domU U) : MeasurableSet domU := by
  rcases hH.hdomU with h | h <;> rw [h]
  · exact measurableSet_Ici
  · exact measurableSet_Ioi
theorem domU_nonneg (hH : Hyp M i domU U) {x : ℝ} (hx : x ∈ domU) : 0 ≤ x := by
  rcases hH.hdomU with h | h <;> rw [h] at hx
  · exact hx
  · exact le_of_lt hx
theorem mul_mem_domU (hH : Hyp M i domU U) {x c : ℝ} (hx : x ∈ domU) (hc : 0 < c) :
    c * x ∈ domU := (C_mul_mem_iff hH hc).2 hx
theorem measurable_indicator_U (hH : Hyp M i domU U) : Measurable (domU.indicator U) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hH.hU.2.2.measurable_piecewise continuousOn_const (measurableSet_domU hH)
theorem U_affine (hH : Hyp M i domU U) : ∃ A s : ℝ, 0 ≤ s ∧ ∀ w ∈ domU, U w ≤ A + s * w := by
  have h1 : (1 : ℝ) ∈ domU := C_pos_mem hH one_pos
  have h2 : (1 / 2 : ℝ) ∈ domU := C_pos_mem hH (by norm_num)
  have hlt : U (1 / 2) < U 1 := hH.hU.1 h2 h1 (by norm_num)
  refine ⟨U 1, 2 * (U 1 - U (1 / 2)), by linarith, fun w hw => ?_⟩
  have hw0 := domU_nonneg hH hw
  rcases le_or_gt w 1 with hw1 | hw1
  · have : U w ≤ U 1 := hH.hU.1.monotoneOn hw h1 hw1
    nlinarith
  · 
    have hne : w - 1 / 2 ≠ 0 := by linarith
    have hab : (w - 1) / (w - 1 / 2) + (1 / 2) / (w - 1 / 2) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hne]; ring
    have key := hH.hU.2.1.concaveOn.2 h2 hw
      (div_nonneg (by linarith : (0:ℝ) ≤ w - 1) (by linarith : (0:ℝ) ≤ w - 1 / 2))
      (div_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) (by linarith : (0:ℝ) ≤ w - 1 / 2)) hab
    simp only [smul_eq_mul] at key
    have hcomb : (w - 1) / (w - 1 / 2) * (1 / 2 : ℝ) + (1 / 2) / (w - 1 / 2) * w = 1 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hne]; ring
    rw [hcomb] at key
    have hpos : 0 < w - 1 / 2 := by linarith
    have : (w - 1) * U (1 / 2) + (1 / 2) * U w ≤ (w - 1 / 2) * U 1 := by
      have := mul_le_mul_of_nonneg_left key hpos.le
      have e : (w - 1 / 2) * ((w - 1) / (w - 1 / 2) * U (1 / 2) + 1 / 2 / (w - 1 / 2) * U w) =
          (w - 1) * U (1 / 2) + (1 / 2) * U w := by
        field_simp; exact mul_div_cancel_left₀ _ (by linarith)
      linarith
    nlinarith
theorem c0_le (hH : Hyp M i domU U) {w : ℝ} (hw : w ∈ domU) :
    c0 domU U ≤ ((U w : ℝ) : EReal) := iInf₂_le w hw
theorem c0_ne_top (hH : Hyp M i domU U) : c0 domU U ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (c0_le hH (C_pos_mem hH one_pos))
theorem c0_Ici (hH : Hyp M i domU U) (h : domU = Set.Ici 0) : c0 domU U = ((U 0 : ℝ) : EReal) := by
  have h0 : (0 : ℝ) ∈ domU := by rw [h]; exact Set.mem_Ici.2 le_rfl
  refine le_antisymm (c0_le hH h0) (le_iInf₂ fun x hx => ?_)
  exact EReal.coe_le_coe_iff.2 (hH.hU.1.monotoneOn h0 hx (domU_nonneg hH hx))
theorem tendsto_U_c0 (hH : Hyp M i domU U) :
    Tendsto (fun x => ((U x : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (c0 domU U)) := by
  rcases hH.hdomU with h | h
  · rw [c0_Ici hH h]
    have h0 : (0 : ℝ) ∈ domU := by rw [h]; exact Set.mem_Ici.2 le_rfl
    have hc : ContinuousWithinAt U domU 0 := hH.hU.2.2 0 h0
    rw [h] at hc
    have : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) := hc.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    exact (continuous_coe_real_ereal.tendsto _).comp this
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact lt_of_lt_of_le ha (c0_le hH (by rw [h]; exact hx))
    · intro a ha
      obtain ⟨x0, hx0, hlt⟩ : ∃ x0 ∈ domU, ((U x0 : ℝ) : EReal) < a := by
        by_contra hne
        push Not at hne
        exact absurd (le_iInf₂ hne : a ≤ c0 domU U) (not_le.2 ha)
      have hx0' : 0 < x0 := by rw [h] at hx0; exact hx0
      filter_upwards [Ioo_mem_nhdsGT hx0'] with x hx
      refine lt_of_le_of_lt ?_ hlt
      exact EReal.coe_le_coe_iff.2 (hH.hU.1.monotoneOn (by rw [h]; exact hx.1) hx0 hx.2.le)
theorem exists_moment (hH : Hyp M i domU U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, ∫⁻ z, ‖z‖ₑ ∂M.QR y ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, hle⟩ := hH.hFM.moment
  exact ⟨K.toReal, ENNReal.toReal_nonneg, fun y => by rw [ENNReal.ofReal_toReal hK]; exact hle y⟩
theorem lintegral_norm_pred_le {K : ℝ} (hK : ∀ y, ∫⁻ z, ‖z‖ₑ ∂M.QR y ≤ ENNReal.ofReal K)
    (ρ : ProbabilityMeasure EY) : ∫⁻ z, ‖z‖ₑ ∂pred M ρ ≤ ENNReal.ofReal K := by
  rw [lintegral_pred M ρ (by fun_prop)]
  calc ∫⁻ y, ∫⁻ z, ‖z‖ₑ ∂M.QR y ∂(ρ : Measure EY) ≤ ∫⁻ _, ENNReal.ofReal K ∂(ρ : Measure EY) :=
        lintegral_mono hK
    _ = ENNReal.ofReal K := by simp
theorem dot_le_norm (a z : Fin d → ℝ) : a ⬝ᵥ z ≤ d * ‖a‖ * ‖z‖ := by
  simp only [dotProduct]
  calc ∑ k, a k * z k ≤ ∑ _k : Fin d, ‖a‖ * ‖z‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        calc a k * z k ≤ |a k * z k| := le_abs_self _
          _ = ‖a k‖ * ‖z k‖ := by rw [abs_mul]; rfl
          _ ≤ ‖a‖ * ‖z‖ := mul_le_mul (norm_le_pi_norm a k) (norm_le_pi_norm z k)
              (norm_nonneg _) (norm_nonneg _)
    _ = d * ‖a‖ * ‖z‖ := by simp [Finset.sum_const, mul_assoc]
theorem isClosed_Dbar (M : Market EY d) (x : ℝ) : IsClosed (Dbar M x) := by
  refine IsSeqClosed.isClosed fun {a} {b} ha hab => ?_
  intro y
  have h := ae_all_iff.2 (fun k => ha k y)
  filter_upwards [h] with z hz
  have ht : Tendsto (fun k => x + a k ⬝ᵥ z) atTop (𝓝 (x + b ⬝ᵥ z)) :=
    tendsto_const_nhds.add (((C_cont_dot_left z).tendsto b).comp hab)
  exact ge_of_tendsto' ht hz
theorem C_comb_eq (x x' t : ℝ) (a a' z : Fin d → ℝ) :
    (1 - t) * x + t * x' + ((1 - t) • a + t • a') ⬝ᵥ z =
      (1 - t) * (x + a ⬝ᵥ z) + t * (x' + a' ⬝ᵥ z) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
theorem Dbar_comb {x x' : ℝ} {a a' : Fin d → ℝ} (ha : a ∈ Dbar M x) (ha' : a' ∈ Dbar M x')
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • a + t • a' ∈ Dbar M ((1 - t) * x + t * x') := by
  intro y
  filter_upwards [ha y, ha' y] with z h1 h2
  rw [C_comb_eq]
  have : 0 ≤ 1 - t := by linarith
  positivity
theorem Dset_comb (hH : Hyp M i domU U) {x x' : ℝ} {a a' : Fin d → ℝ}
    (ha : a ∈ Dset M i domU x) (ha' : a' ∈ Dset M i domU x') {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (1 - t) • a + t • a' ∈ Dset M i domU ((1 - t) * x + t * x') := by
  intro y
  filter_upwards [ha y, ha' y] with z h1 h2
  rw [C_comb_eq]
  have e : (1 + i) * ((1 - t) * (x + a ⬝ᵥ z) + t * (x' + a' ⬝ᵥ z)) =
      (1 - t) • ((1 + i) * (x + a ⬝ᵥ z)) + t • ((1 + i) * (x' + a' ⬝ᵥ z)) := by
    simp only [smul_eq_mul]; ring
  rw [e]
  exact C_convex hH h1 h2 (by linarith) ht0 (by ring)
theorem Dset_subset_Dbar (hH : Hyp M i domU U) (x : ℝ) : Dset M i domU x ⊆ Dbar M x := by
  intro a ha y
  filter_upwards [ha y] with z hz
  exact (mul_nonneg_iff_of_pos_left (C_one_add_pos hH)).1 (domU_nonneg hH hz)
theorem Dset_eq_Dbar_of_Ici (hH : Hyp M i domU U) (h : domU = Set.Ici 0) (x : ℝ) :
    Dset M i domU x = Dbar M x := by
  refine Set.Subset.antisymm (Dset_subset_Dbar hH x) fun a ha y => ?_
  filter_upwards [ha y] with z hz
  rw [h]
  exact mul_nonneg (C_one_add_pos hH).le hz
theorem mem_Dset_Ioi_iff (hH : Hyp M i domU U) (h : domU = Set.Ioi 0) (x : ℝ)
    (a : Fin d → ℝ) : a ∈ Dset M i domU x ↔ ∀ y, ∀ᵐ z ∂M.QR y, 0 < x + a ⬝ᵥ z := by
  have e : ∀ u : ℝ, (1 + i) * u ∈ domU ↔ 0 < u := fun u => by
    rw [h]; exact mul_pos_iff_of_pos_left (C_one_add_pos hH)
  constructor
  · intro ha y; filter_upwards [ha y] with z hz; exact (e _).1 hz
  · intro ha y; filter_upwards [ha y] with z hz; exact (e _).2 hz
theorem zero_mem_Dset (hH : Hyp M i domU U) {x : ℝ} (hx : x ∈ domU) :
    (0 : Fin d → ℝ) ∈ Dset M i domU x := by
  intro y
  refine Eventually.of_forall fun z => ?_
  simp only [zero_dotProduct, add_zero]
  exact mul_mem_domU hH hx (C_one_add_pos hH)
theorem Dset_mono (hH : Hyp M i domU U) {x x' : ℝ} (h : x ≤ x') :
    Dset M i domU x ⊆ Dset M i domU x' := by
  intro a ha y
  filter_upwards [ha y] with z hz
  exact C_mem_of_le hH hz (mul_le_mul_of_nonneg_left (by linarith) (C_one_add_pos hH).le)
theorem smul_mem_Dset_iff (hH : Hyp M i domU U) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (a : Fin d → ℝ) : t • a ∈ Dset M i domU (t * x) ↔ a ∈ Dset M i domU x := by
  have e : ∀ z, (1 + i) * (t * x + (t • a) ⬝ᵥ z) = t * ((1 + i) * (x + a ⬝ᵥ z)) := fun z => by
    simp only [smul_dotProduct, smul_eq_mul]; ring
  constructor
  · intro ha y; filter_upwards [ha y] with z hz; rw [e] at hz; exact (C_mul_mem_iff hH ht).1 hz
  · intro ha y; filter_upwards [ha y] with z hz; show _ ∈ domU; rw [e]; exact (C_mul_mem_iff hH ht).2 hz
theorem smul_mem_Dset_of_Dbar (hH : Hyp M i domU U) {x : ℝ} (hx : 0 < x) {a : Fin d → ℝ}
    (ha : a ∈ Dbar M x) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : t • a ∈ Dset M i domU x := by
  intro y
  filter_upwards [ha y] with z hz
  apply C_pos_mem hH
  have e : x + (t • a) ⬝ᵥ z = (1 - t) * x + t * (x + a ⬝ᵥ z) := by
    simp only [smul_dotProduct, smul_eq_mul]; ring
  rw [e]
  have : 0 < (1 - t) * x := mul_pos (by linarith) hx
  have : 0 ≤ t * (x + a ⬝ᵥ z) := mul_nonneg ht0 hz
  have := C_one_add_pos hH
  positivity
theorem simplex_mem_Dset (hH : Hyp M i domU U) {x : ℝ} (hx : 0 < x) (β : Fin d → ℝ)
    (hβ : ∀ k, 0 ≤ β k) (hβs : ∑ k, β k ≤ 1 / 2) :
    x • β ∈ Dset M i domU x ∧ ∀ y, ∀ᵐ z ∂M.QR y, x / 2 ≤ x + (x • β) ⬝ᵥ z := by
  have hb : ∀ y, ∀ᵐ z ∂M.QR y, x / 2 ≤ x + (x • β) ⬝ᵥ z := by
    intro y
    filter_upwards [M.relRisk_gt y] with z hz
    have h1 : -(∑ k, β k) ≤ β ⬝ᵥ z := by
      simp only [dotProduct]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ => by nlinarith [hβ k, hz k]
    simp only [smul_dotProduct, smul_eq_mul]
    nlinarith
  refine ⟨fun y => ?_, hb⟩
  filter_upwards [hb y] with z hz
  exact C_pos_mem hH (mul_pos (C_one_add_pos hH) (by linarith))
theorem C_measurableSet_lin (hH : Hyp M i domU U) (x : ℝ) (a : Fin d → ℝ) :
    MeasurableSet {z : Fin d → ℝ | (1 + i) * (x + a ⬝ᵥ z) ∈ domU} :=
  ((continuous_const.mul (continuous_const.add (C_cont_dot_right a))).measurable)
    (measurableSet_domU hH)
theorem C_measurableSet_Dbar (x : ℝ) (a : Fin d → ℝ) :
    MeasurableSet {z : Fin d → ℝ | 0 ≤ x + a ⬝ᵥ z} :=
  measurableSet_le measurable_const (continuous_const.add (C_cont_dot_right a)).measurable
theorem ae_pred_of_mem_Dset (hH : Hyp M i domU U) (ρ : ProbabilityMeasure EY) {x : ℝ}
    {a : Fin d → ℝ} (ha : a ∈ Dset M i domU x) :
    ∀ᵐ z ∂pred M ρ, (1 + i) * (x + a ⬝ᵥ z) ∈ domU :=
  ae_pred_of_forall M ρ (C_measurableSet_lin hH x a) ha
theorem ae_pred_of_mem_Dbar (ρ : ProbabilityMeasure EY) {x : ℝ} {a : Fin d → ℝ}
    (ha : a ∈ Dbar M x) : ∀ᵐ z ∂pred M ρ, 0 ≤ x + a ⬝ᵥ z :=
  ae_pred_of_forall M ρ (C_measurableSet_Dbar x a) ha
theorem mem_domU_of_ae_pred (hH : Hyp M i domU U) (ρ : ProbabilityMeasure EY) (x : ℝ)
    (a : Fin d → ℝ) (h : ∀ᵐ z ∂pred M ρ, (1 + i) * (x + a ⬝ᵥ z) ∈ domU) :
    x ∈ domU ∧ a ∈ Dset M i domU x := by
  obtain ⟨y0, hy0⟩ := exists_of_ae_pred M ρ (C_measurableSet_lin hH x a) h
  refine ⟨?_, fun y => ?_⟩
  · by_contra hx
    have hx' : x ≤ 0 := by
      by_contra hpos; exact hx (C_pos_mem hH (lt_of_not_ge hpos))
    rcases hH.hdomU with hd | hd
    · have hxlt : x < 0 := by
        rcases lt_or_eq_of_le hx' with h' | h'
        · exact h'
        · exact absurd (by rw [hd, h']; exact Set.mem_Ici.2 le_rfl) hx
      refine C_NA_strict hH y0 a (c := -x) (by linarith) ?_
      filter_upwards [hy0] with z hz
      rw [hd] at hz
      have := (mul_nonneg_iff_of_pos_left (C_one_add_pos hH)).1 hz
      linarith
    · have h0 : ∀ᵐ z ∂M.QR y0, 0 ≤ a ⬝ᵥ z := by
        filter_upwards [hy0] with z hz
        rw [hd] at hz
        have := (mul_pos_iff_of_pos_left (C_one_add_pos hH)).1 hz
        linarith
      have h1 := hH.hFM.noArbitrage y0 a h0
      obtain ⟨z, hz1, hz2⟩ := (hy0.and h1).exists
      rw [hd] at hz1
      have := (mul_pos_iff_of_pos_left (C_one_add_pos hH)).1 hz1
      linarith
  · have : a ∈ {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y0, (1 + i) * (x + a ⬝ᵥ z) ∈ domU} := hy0
    rw [hH.hD x y0 y] at this
    exact this
theorem Dbar_of_neg (hH : Hyp M i domU U) {x : ℝ} (hx : x < 0) : Dbar M x = ∅ := by
  obtain ⟨y⟩ := C_nonempty M
  refine Set.eq_empty_of_forall_notMem fun a ha => ?_
  refine C_NA_strict hH y a (c := -x) (by linarith) ?_
  filter_upwards [ha y] with z hz
  linarith
theorem mem_Dbar_zero_iff (hH : Hyp M i domU U) (a : Fin d → ℝ) :
    a ∈ Dbar M 0 ↔ a ∈ kerL M := by
  constructor
  · intro ha y
    exact hH.hFM.noArbitrage y a ((ha y).mono fun z hz => by simpa using hz)
  · intro ha y
    filter_upwards [ha y] with z hz
    simp [hz]
theorem not_ae_eq_of_ne (hH : Hyp M i domU U) (ρ : ProbabilityMeasure EY) {x x' : ℝ}
    (hxx : x ≠ x') (a a' : Fin d → ℝ) : ¬ (∀ᵐ z ∂pred M ρ, x + a ⬝ᵥ z = x' + a' ⬝ᵥ z) := by
  intro h
  have hS : MeasurableSet {z : Fin d → ℝ | x + a ⬝ᵥ z = x' + a' ⬝ᵥ z} :=
    measurableSet_eq_fun (continuous_const.add (C_cont_dot_right a)).measurable
      (continuous_const.add (C_cont_dot_right a')).measurable
  obtain ⟨y, hy⟩ := exists_of_ae_pred M ρ hS h
  rcases lt_or_gt_of_ne hxx with hlt | hlt
  · refine C_NA_strict hH y (a - a') (c := x' - x) (by linarith) ?_
    filter_upwards [hy] with z hz
    have hz' : x + a ⬝ᵥ z = x' + a' ⬝ᵥ z := hz
    rw [sub_dotProduct]; linarith
  · refine C_NA_strict hH y (a' - a) (c := x - x') (by linarith) ?_
    filter_upwards [hy] with z hz
    have hz' : x + a ⬝ᵥ z = x' + a' ⬝ᵥ z := hz
    rw [sub_dotProduct]; linarith
theorem C_prj_eq (a : Fin d → ℝ) :
    prj M a = (kerC M).projection (kerL M) (isCompl_kerL M).symm a := rfl
theorem C_sub_prj_mem (a : Fin d → ℝ) : a - prj M a ∈ kerL M := by
  rw [C_prj_eq, ← Submodule.projection_eq_self_sub_projection]
  exact Submodule.projection_apply_mem _ _
theorem C_prj_mem (a : Fin d → ℝ) : prj M a ∈ kerC M := by
  rw [C_prj_eq]; exact Submodule.projection_apply_mem _ _
theorem prj_dot_ae (M : Market EY d) (a : Fin d → ℝ) (y : EY) :
    ∀ᵐ z ∂M.QR y, prj M a ⬝ᵥ z = a ⬝ᵥ z := by
  filter_upwards [C_sub_prj_mem (M := M) a y] with z hz
  rw [sub_dotProduct] at hz; linarith
theorem prj_prj (M : Market EY d) (a : Fin d → ℝ) : prj M (prj M a) = prj M a := by
  rw [C_prj_eq (prj M a), Submodule.projection_eq_self_iff]
  exact C_prj_mem a
theorem prj_eq_iff (M : Market EY d) (a b : Fin d → ℝ) : prj M a = prj M b ↔ a - b ∈ kerL M := by
  rw [← sub_eq_zero, ← map_sub, C_prj_eq, Submodule.projection_apply_eq_zero_iff]
theorem prj_mem_Dbar_iff (M : Market EY d) {x : ℝ} (a : Fin d → ℝ) :
    prj M a ∈ Dbar M x ↔ a ∈ Dbar M x := by
  constructor
  · intro ha y; filter_upwards [ha y, prj_dot_ae M a y] with z h1 h2; rwa [h2] at h1
  · intro ha y; filter_upwards [ha y, prj_dot_ae M a y] with z h1 h2; rwa [h2]
theorem prj_mem_Dset_iff (M : Market EY d) {x : ℝ} (a : Fin d → ℝ) :
    prj M a ∈ Dset M i domU x ↔ a ∈ Dset M i domU x := by
  constructor
  · intro ha y; filter_upwards [ha y, prj_dot_ae M a y] with z h1 h2; rwa [h2] at h1
  · intro ha y; filter_upwards [ha y, prj_dot_ae M a y] with z h1 h2; show _ ∈ domU; rwa [h2]
theorem C_mem_kerL_of_ae (hH : Hyp M i domU U) {b : Fin d → ℝ} {y0 : EY}
    (h : ∀ᵐ z ∂M.QR y0, b ⬝ᵥ z = 0) : b ∈ kerL M := by
  intro y
  have hF : IsClosed {z : Fin d → ℝ | b ⬝ᵥ z = 0} :=
    isClosed_eq (C_cont_dot_right b) continuous_const
  exact C_ae_closed hH hF h y
theorem not_ae_eq_of_prj_ne (hH : Hyp M i domU U) (ρ : ProbabilityMeasure EY) {a b : Fin d → ℝ}
    (h : prj M a ≠ prj M b) : ¬ (∀ᵐ z ∂pred M ρ, a ⬝ᵥ z = b ⬝ᵥ z) := by
  intro hab
  have hS : MeasurableSet {z : Fin d → ℝ | a ⬝ᵥ z = b ⬝ᵥ z} :=
    measurableSet_eq_fun (C_cont_dot_right a).measurable (C_cont_dot_right b).measurable
  obtain ⟨y, hy⟩ := exists_of_ae_pred M ρ hS hab
  refine h ((prj_eq_iff M a b).2 (C_mem_kerL_of_ae hH (y0 := y) ?_))
  filter_upwards [hy] with z hz
  have hz' : a ⬝ᵥ z = b ⬝ᵥ z := hz
  rw [sub_dotProduct]; linarith
theorem exists_prj_bound (hH : Hyp M i domU U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ a ∈ Dbar M x, ‖prj M a‖ ≤ C * x := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ k : ℕ, ∃ x : ℝ, 0 ≤ x ∧ ∃ a ∈ Dbar M x, (k : ℝ) * x < ‖prj M a‖ :=
    fun k => by
      obtain ⟨x, hx, a, ha, hlt⟩ := hcon k (Nat.cast_nonneg k)
      exact ⟨x, hx, a, ha, hlt⟩
  choose x hx a ha hlt using hseq
  set p : ℕ → Fin d → ℝ := fun k => prj M (a k) with hp
  have hpn : ∀ k, 0 < ‖p k‖ := fun k =>
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (hx k)) (hlt k)
  set b : ℕ → Fin d → ℝ := fun k => ‖p k‖⁻¹ • p k with hb
  have hbn : ∀ k, ‖b k‖ = 1 := fun k => by
    rw [hb]; simp only; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpn k).ne']
  have hbC : ∀ k, b k ∈ kerC M := fun k => (kerC M).smul_mem _ (C_prj_mem (a k))
  set S : Set (Fin d → ℝ) := Metric.sphere 0 1 ∩ (kerC M : Set (Fin d → ℝ)) with hS
  have hScomp : IsCompact S :=
    (isCompact_sphere 0 1).inter_right (Submodule.closed_of_finiteDimensional _)
  have hbS : ∀ k, b k ∈ S := fun k => ⟨by simp [hbn k], hbC k⟩
  obtain ⟨c, hcS, φ, hφ, hlim⟩ := hScomp.tendsto_subseq hbS
  set r : ℕ → ℝ := fun k => x k / ‖p k‖ with hr
  have hr0 : ∀ k, 0 ≤ r k := fun k => div_nonneg (hx k) (hpn k).le
  have hr1 : ∀ k, 1 ≤ k → r k ≤ 1 / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [hr]; simp only
    rw [div_le_div_iff₀ (hpn k) hkpos]
    have := hlt k
    linarith
  have hrlim : Tendsto (r ∘ φ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun k => hr0 _) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hφk : k ≤ φ k := hφ.id_le k
    calc (r ∘ φ) k ≤ 1 / (φ k : ℝ) := hr1 (φ k) (le_trans hk hφk)
      _ ≤ 1 / (k : ℝ) := by
        apply one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hφk)
  obtain ⟨y⟩ := C_nonempty M
  have hall : ∀ᵐ z ∂M.QR y, ∀ k, 0 ≤ x k + p k ⬝ᵥ z :=
    ae_all_iff.2 fun k => (prj_mem_Dbar_iff M (a k)).2 (ha k) y
  have hc0 : ∀ᵐ z ∂M.QR y, 0 ≤ c ⬝ᵥ z := by
    filter_upwards [hall] with z hz
    have hdiv : ∀ k, 0 ≤ r k + b k ⬝ᵥ z := by
      intro k
      have e : r k + b k ⬝ᵥ z = ‖p k‖⁻¹ * (x k + p k ⬝ᵥ z) := by
        rw [hr, hb]; simp only [smul_dotProduct, smul_eq_mul]; rw [div_eq_inv_mul]; ring
      rw [e]; exact mul_nonneg (inv_nonneg.2 (hpn k).le) (hz k)
    have ht : Tendsto (fun k => r (φ k) + b (φ k) ⬝ᵥ z) atTop (𝓝 (0 + c ⬝ᵥ z)) :=
      hrlim.add (((C_cont_dot_left z).tendsto c).comp hlim)
    rw [zero_add] at ht
    exact ge_of_tendsto' ht fun k => hdiv (φ k)
  have hcL : c ∈ kerL M := C_mem_kerL_of_ae hH (hH.hFM.noArbitrage y c hc0)
  have hc0' : c = 0 := (Submodule.disjoint_def.1 (isCompl_kerL M).disjoint) c hcL hcS.2
  have : ‖c‖ = 1 := by simpa using hcS.1
  rw [hc0', norm_zero] at this
  exact zero_ne_one this
theorem exists_dot_bound (hH : Hyp M i domU U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ a ∈ Dbar M x, ∀ y,
      ∀ᵐ z ∂M.QR y, a ⬝ᵥ z ≤ C * x * ‖z‖ := by
  obtain ⟨C, hC, hb⟩ := exists_prj_bound hH
  refine ⟨d * C, by positivity, fun x hx a ha y => ?_⟩
  filter_upwards [prj_dot_ae M a y] with z hz
  rw [← hz]
  calc prj M a ⬝ᵥ z ≤ d * ‖prj M a‖ * ‖z‖ := dot_le_norm _ _
    _ ≤ d * (C * x) * ‖z‖ := by
        gcongr
        exact hb x hx a ha
    _ = d * C * x * ‖z‖ := by ring
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
open BauerleRiederMDP.RegimeSwitching (eint)
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ} {M : Market EY d} {i : ℝ} {domU : Set ℝ}
  {U : ℝ → ℝ} {n : ℕ}
theorem D2_pos_mem (hH : Hyp M i domU U) {w : ℝ} (hw : 0 < w) : w ∈ domU := by
  rcases hH.hdomU with h | h <;> rw [h] <;> simp [hw.le, hw]
theorem D2_one_add_pos (hH : Hyp M i domU U) : 0 < 1 + i := by linarith [hH.hi]
theorem D2_meas_dot (a : Fin d → ℝ) : Measurable (fun z : Fin d → ℝ => a ⬝ᵥ z) := by
  simp only [dotProduct]; fun_prop
theorem D2_cont_dot (z : Fin d → ℝ) : Continuous (fun a : Fin d → ℝ => a ⬝ᵥ z) := by
  simp only [dotProduct]; fun_prop
theorem D2_meas_Phi (M : Market EY d) (ρ : ProbabilityMeasure EY) :
    Measurable (fun z => M.Phi ρ z) :=
  (measurable_Phi M).comp (measurable_const.prodMk measurable_id)
theorem Wb_eq_W (hH : Hyp M i domU U) (hn : WGood M i domU U n) {w : ℝ} (hw : w ∈ domU)
    (ρ : ProbabilityMeasure EY) : Wb M i domU U n w ρ = W M i domU U n w ρ := by
  unfold Wb
  by_cases hw0 : 0 < w
  · simp [hw0]
  · have hw0' : w = 0 := le_antisymm (not_lt.1 hw0) (domU_nonneg hH hw)
    subst hw0'
    have hIci : domU = Set.Ici 0 := by
      rcases hH.hdomU with h | h
      · exact h
      · rw [h] at hw; exact absurd (Set.mem_Ioi.1 hw) (lt_irrefl 0)
    simp [c0_Ici hH hIci, hn.zero hIci ρ]
theorem Qp_W_eq_Qp_Wt (hH : Hyp M i domU U) {x : ℝ} (ρ : ProbabilityMeasure EY) {a : Fin d → ℝ}
    (ha : a ∈ Dset M i domU x) :
    Qp M i (W M i domU U n) x ρ a = Qp M i (Wt M i domU U n) x ρ a := by
  unfold Qp
  apply eint_congr_ae
  filter_upwards [ae_pred_of_mem_Dset hH ρ ha] with z hz
  simp only [Wt]
  rw [Set.indicator_of_mem hz]
theorem Qb_eq_Qp (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x : ℝ}
    (ρ : ProbabilityMeasure EY) {a : Fin d → ℝ} (ha : a ∈ Dset M i domU x) :
    Qb M i domU U n x ρ a = Qp M i (W M i domU U n) x ρ a := by
  unfold Qb Qp
  apply eint_congr_ae
  filter_upwards [ae_pred_of_mem_Dset hH ρ ha] with z hz
  exact Wb_eq_W hH hn hz _
theorem Qb_prj (x : ℝ) (ρ : ProbabilityMeasure EY) (a : Fin d → ℝ) :
    Qb M i domU U n x ρ (prj M a) = Qb M i domU U n x ρ a := by
  unfold Qb
  apply eint_congr_ae
  have hS : MeasurableSet {z : Fin d → ℝ | prj M a ⬝ᵥ z = a ⬝ᵥ z} :=
    measurableSet_eq_fun (D2_meas_dot _) (D2_meas_dot _)
  filter_upwards [ae_pred_of_forall M ρ hS (fun y => prj_dot_ae M a y)] with z hz
  rw [show prj M a ⬝ᵥ z = a ⬝ᵥ z from hz]
theorem measurable_Wb (hH : Hyp M i domU U) (hn : WGood M i domU U n) :
    Measurable (fun p : ℝ × ProbabilityMeasure EY => Wb M i domU U n p.1 p.2) := by
  have heq : (fun p : ℝ × ProbabilityMeasure EY => Wb M i domU U n p.1 p.2) =
      fun p => if 0 < p.1 then Wt M i domU U n p.1 p.2 else
        (if p.1 = 0 then c0 domU U else ⊥) := by
    funext p
    unfold Wb Wt
    by_cases h1 : 0 < p.1
    · simp [h1, Set.indicator_of_mem (D2_pos_mem hH h1)]
    · simp [h1]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) hn.meas
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
      measurable_const)
theorem D2_meas_F (hH : Hyp M i domU U) (hn : WGood M i domU U n) (x : ℝ)
    (ρ : ProbabilityMeasure EY) (a : Fin d → ℝ) :
    Measurable (fun z => Wb M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z)) :=
  (measurable_Wb hH hn).comp
    (((measurable_const.add (D2_meas_dot a)).const_mul (1 + i)).prodMk (D2_meas_Phi M ρ))
theorem D2_Wb_ub (hH : Hyp M i domU U) (hn : WGood M i domU U n) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ w : ℝ, 0 ≤ w → ∀ ρ' : ProbabilityMeasure EY,
      Wb M i domU U n w ρ' ≤ ((A + B * w : ℝ) : EReal) := by
  obtain ⟨A, B, hB, h⟩ := hn.upper
  have h1 : (1 : ℝ) ∈ domU := D2_pos_mem hH one_pos
  refine ⟨max A (U 1), B, hB, fun w hw ρ' => ?_⟩
  unfold Wb
  split_ifs with h0 h00
  · exact (h w (D2_pos_mem hH h0) ρ').trans
      (EReal.coe_le_coe_iff.2 (by linarith [le_max_left A (U 1)]))
  · subst h00
    refine (c0_le hH h1).trans ?_
    exact EReal.coe_le_coe_iff.2 (by simp)
  · exact bot_le
theorem D2_Wb_ne_top (hH : Hyp M i domU U) (hn : WGood M i domU U n) {w : ℝ} (hw : 0 ≤ w)
    (ρ' : ProbabilityMeasure EY) : Wb M i domU U n w ρ' ≠ ⊤ := by
  obtain ⟨A, B, _, h⟩ := D2_Wb_ub hH hn
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (h w hw ρ')
theorem D2_integrable_norm {μ : Measure (Fin d → ℝ)} {K : ℝ}
    (hK : ∫⁻ z, ‖z‖ₑ ∂μ ≤ ENNReal.ofReal K) : Integrable (fun z : Fin d → ℝ => ‖z‖) μ := by
  refine ⟨by fun_prop, ?_⟩
  simp only [HasFiniteIntegral, enorm_norm]
  exact lt_of_le_of_lt hK ENNReal.ofReal_lt_top
theorem D2_eint_coe_int {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ] {g : (Fin d → ℝ) → ℝ}
    (hg : Integrable g μ) : eint μ (fun z => ((g z : ℝ) : EReal)) = ((∫ z, g z ∂μ : ℝ) : EReal) := by
  rw [eint_coe_eq μ hg.aestronglyMeasurable hg.lintegral_lt_top.ne, if_pos hg]
theorem D2_eint_affine {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∫⁻ z, ‖z‖ₑ ∂μ ≤ ENNReal.ofReal K) (c b : ℝ) (hb : 0 ≤ b) :
    eint μ (fun z => ((c + b * ‖z‖ : ℝ) : EReal)) ≤ ((c + b * K : ℝ) : EReal) := by
  have hn := D2_integrable_norm hK
  have hg : Integrable (fun z : Fin d → ℝ => c + b * ‖z‖) μ :=
    (integrable_const c).add (hn.const_mul b)
  rw [D2_eint_coe_int hg]
  refine EReal.coe_le_coe_iff.2 ?_
  rw [integral_add (integrable_const c) (hn.const_mul b), integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h2 : ∫ z, ‖z‖ ∂μ ≤ K := by
    rw [integral_norm_eq_lintegral_enorm (by fun_prop)]
    exact ENNReal.toReal_le_of_le_ofReal hK0 hK
  nlinarith
theorem exists_Qb_bound (hH : Hyp M i domU U) (hn : WGood M i domU U n) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x → ∀ a ∈ Dbar M x, ∀ ρ : ProbabilityMeasure EY,
      Qb M i domU U n x ρ a ≤ ((A + B * x : ℝ) : EReal) := by
  obtain ⟨A1, B, hB, hub⟩ := D2_Wb_ub hH hn
  obtain ⟨C, hC, hdot⟩ := exists_dot_bound hH
  obtain ⟨K, hK0, hmom⟩ := exists_moment hH
  have hi1 := D2_one_add_pos hH
  refine ⟨A1, B * (1 + i) * (1 + C * K), by positivity, fun x hx a ha ρ => ?_⟩
  have hS : MeasurableSet {z : Fin d → ℝ | a ⬝ᵥ z ≤ C * x * ‖z‖} :=
    measurableSet_le (D2_meas_dot a) (measurable_const.mul measurable_norm)
  have hae := ae_pred_of_forall M ρ hS (fun y => hdot x hx a ha y)
  unfold Qb
  calc eint (pred M ρ) (fun z => Wb M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z))
      ≤ eint (pred M ρ) (fun z => (((A1 + B * (1 + i) * x) + (B * (1 + i) * C * x) * ‖z‖ : ℝ) : EReal)) := by
        apply eint_mono_ae
        filter_upwards [hae, ae_pred_of_mem_Dbar ρ ha] with z hz1 hz2
        replace hz1 : a ⬝ᵥ z ≤ C * x * ‖z‖ := hz1
        refine (hub _ (mul_nonneg hi1.le hz2) _).trans (EReal.coe_le_coe_iff.2 ?_)
        have : B * ((1 + i) * (x + a ⬝ᵥ z)) ≤ B * ((1 + i) * (x + C * x * ‖z‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hi1.le) hB
        nlinarith
    _ ≤ ((A1 + B * (1 + i) * x + B * (1 + i) * C * x * K : ℝ) : EReal) :=
        D2_eint_affine hK0 (lintegral_norm_pred_le hmom ρ) _ _ (by positivity)
    _ = ((A1 + B * (1 + i) * (1 + C * K) * x : ℝ) : EReal) := by congr 1; ring
theorem Qb_zero_ge (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x : ℝ} (hx : x ∈ domU)
    (ρ : ProbabilityMeasure EY) :
    ((U ((1 + i) ^ (n + 1) * x) : ℝ) : EReal) ≤ Qb M i domU U n x ρ 0 := by
  have hx' : (1 + i) * x ∈ domU := mul_mem_domU hH hx (D2_one_add_pos hH)
  unfold Qb
  rw [← eint_const (pred M ρ) ((U ((1 + i) ^ (n + 1) * x) : ℝ) : EReal)]
  apply eint_mono_ae
  refine Eventually.of_forall (fun z => ?_)
  simp only [zero_dotProduct, add_zero]
  rw [Wb_eq_W hH hn hx']
  have := hn.lower _ hx' (M.Phi ρ z)
  rwa [show (1 + i) ^ n * ((1 + i) * x) = (1 + i) ^ (n + 1) * x by ring] at this
theorem D2_Wb_cont (hH : Hyp M i domU U) (hn : WGood M i domU U n) (ρ' : ProbabilityMeasure EY)
    {w : ℝ} (hw : 0 ≤ w) :
    ContinuousWithinAt (fun v => Wb M i domU U n v ρ') (Set.Ici 0) w := by
  rcases hw.lt_or_eq with hpos | h0
  · apply ContinuousAt.continuousWithinAt
    have hdom : domU ∈ 𝓝 w :=
      Filter.mem_of_superset (Ioi_mem_nhds hpos) (fun v hv => D2_pos_mem hH hv)
    have h1 : ContinuousAt (fun v => W M i domU U n v ρ') w :=
      (hn.cont ρ' w (D2_pos_mem hH hpos)).continuousAt hdom
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hpos] with v hv
    simp [Wb, (show 0 < v from hv)]
  · subst h0
    rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    have hW0 : Wb M i domU U n 0 ρ' = c0 domU U := by simp [Wb]
    show Tendsto _ _ (𝓝 (Wb M i domU U n 0 ρ'))
    rw [hW0]
    refine (hn.lim0 ρ').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    simp [Wb, (show 0 < v from hv)]
theorem Qb_usc (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x : ℝ} (hx : 0 ≤ x)
    (ρ : ProbabilityMeasure EY) {a : ℕ → Fin d → ℝ} {b : Fin d → ℝ}
    (ha : ∀ k, a k ∈ Dbar M x) (hab : Tendsto a atTop (𝓝 b)) :
    limsup (fun k => Qb M i domU U n x ρ (a k)) atTop ≤ Qb M i domU U n x ρ b := by
  obtain ⟨A1, B, hB, hub⟩ := D2_Wb_ub hH hn
  obtain ⟨K, hK0, hmom⟩ := exists_moment hH
  have hi1 := D2_one_add_pos hH
  obtain ⟨Mb, hMb⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto a hab)
  have hMb' : ∀ k, ‖a k‖ ≤ Mb := fun k => hMb _ ⟨k, rfl⟩
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb' 0)
  have hb : b ∈ Dbar M x := (isClosed_Dbar M x).mem_of_tendsto hab (Eventually.of_forall ha)
  have hint : Integrable (fun z : Fin d → ℝ => A1 + B * ((1 + i) * (x + d * Mb * ‖z‖))) (pred M ρ) := by
    have hn' := D2_integrable_norm (lintegral_norm_pred_le hmom ρ)
    have : (fun z : Fin d → ℝ => A1 + B * ((1 + i) * (x + d * Mb * ‖z‖))) =
        fun z => (A1 + B * (1 + i) * x) + (B * (1 + i) * d * Mb) * ‖z‖ := by
      funext z; ring
    rw [this]
    exact (integrable_const _).add (hn'.const_mul _)
  unfold Qb
  refine eint_limsup_le (pred M ρ) (fun k => D2_meas_F hH hn x ρ (a k)) (D2_meas_F hH hn x ρ b)
    ?_ ?_ hint
  · filter_upwards [ae_pred_of_mem_Dbar ρ hb, ae_all_iff.2 (fun k => ae_pred_of_mem_Dbar ρ (ha k))]
      with z hzb hzk
    have hw : Tendsto (fun k => (1 + i) * (x + a k ⬝ᵥ z)) atTop
        (𝓝 ((1 + i) * (x + b ⬝ᵥ z))) := by
      have hc : Continuous (fun a' : Fin d → ℝ => (1 + i) * (x + a' ⬝ᵥ z)) :=
        continuous_const.mul (continuous_const.add (D2_cont_dot z))
      exact (hc.tendsto b).comp hab
    have hw' : Tendsto (fun k => (1 + i) * (x + a k ⬝ᵥ z)) atTop
        (𝓝[Set.Ici 0] ((1 + i) * (x + b ⬝ᵥ z))) :=
      tendsto_nhdsWithin_iff.2 ⟨hw, Eventually.of_forall (fun k =>
        Set.mem_Ici.2 (mul_nonneg hi1.le (hzk k)))⟩
    exact (D2_Wb_cont hH hn (M.Phi ρ z) (mul_nonneg hi1.le hzb)).tendsto.comp hw'
  · intro k
    refine Eventually.of_forall (fun z => ?_)
    by_cases hw : 0 ≤ (1 + i) * (x + a k ⬝ᵥ z)
    · refine (hub _ hw _).trans (EReal.coe_le_coe_iff.2 ?_)
      have h1 : a k ⬝ᵥ z ≤ d * Mb * ‖z‖ := by
        have := dot_le_norm (a k) z
        have h2 : (d : ℝ) * ‖a k‖ * ‖z‖ ≤ d * Mb * ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMb' k) (Nat.cast_nonneg _))
            (norm_nonneg _)
        linarith
      have : B * ((1 + i) * (x + a k ⬝ᵥ z)) ≤ B * ((1 + i) * (x + d * Mb * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hi1.le) hB
      linarith
    · have : ¬ 0 < (1 + i) * (x + a k ⬝ᵥ z) := fun h => hw h.le
      have hne : (1 + i) * (x + a k ⬝ᵥ z) ≠ 0 := fun h => hw h.ge
      simp [Wb, this, hne]
theorem D2_conc_end {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ioi 0) f)
    (hc : ContinuousWithinAt f (Set.Ici 0) 0) {y s : ℝ} (hy : 0 < y) (hs0 : 0 < s)
    (hs1 : s < 1) : (1 - s) * f 0 + s * f y ≤ f (s * y) := by
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    have := hf.concaveOn.continuousOn_interior
    rwa [interior_Ioi] at this
  have hL : Tendsto (fun e => (1 - s) * f e + s * f y) (𝓝[>] 0) (𝓝 ((1 - s) * f 0 + s * f y)) := by
    have : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := continuousWithinAt_Ioi_iff_Ici.2 hc
    exact (this.const_mul _).add_const _
  have hR : Tendsto (fun e => f ((1 - s) * e + s * y)) (𝓝[>] 0) (𝓝 (f (s * y))) := by
    have hca : ContinuousAt f (s * y) := hcont.continuousAt (Ioi_mem_nhds (by positivity))
    have h1 : Tendsto (fun e : ℝ => (1 - s) * e + s * y) (𝓝 0) (𝓝 (s * y)) := by
      have : Continuous (fun e : ℝ => (1 - s) * e + s * y) := by fun_prop
      simpa using this.tendsto 0
    exact hca.tendsto.comp (h1.mono_left nhdsWithin_le_nhds)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have := hf.concaveOn.2 (show e ∈ Set.Ioi 0 from he) (show y ∈ Set.Ioi 0 from hy)
    (by linarith : (0 : ℝ) ≤ 1 - s) hs0.le (by ring)
  simpa [smul_eq_mul] using this
theorem D2_conc_end_strict {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ioi 0) f)
    (hc : ContinuousWithinAt f (Set.Ici 0) 0) {y s : ℝ} (hy : 0 < y) (hs0 : 0 < s)
    (hs1 : s < 1) : (1 - s) * f 0 + s * f y < f (s * y) := by
  have h1 := D2_conc_end hf hc hy (half_pos hs0) (by linarith)
  have hp : 0 < s / 2 * y := by positivity
  have hpy : s / 2 * y ≠ y := by
    intro h
    have : s / 2 = 1 := by
      have := mul_right_cancel₀ hy.ne' (h.trans (one_mul y).symm)
      exact this
    linarith
  have hd : (0 : ℝ) < 1 - s / 2 := by linarith
  have hl : 0 < (1 - s) / (1 - s / 2) := div_pos (by linarith) hd
  have hm : 0 < (s / 2) / (1 - s / 2) := div_pos (by linarith) hd
  have e1 : (1 - s) / (1 - s / 2) * (1 - s / 2) = 1 - s := div_mul_cancel₀ _ hd.ne'
  have e2 : (1 - s) / (1 - s / 2) * (s / 2) + (s / 2) / (1 - s / 2) = s := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
  have hlm : (1 - s) / (1 - s / 2) + (s / 2) / (1 - s / 2) = 1 := by
    linear_combination e1 + e2
  have hcomb : (1 - s) / (1 - s / 2) * (s / 2 * y) + (s / 2) / (1 - s / 2) * y = s * y := by
    linear_combination y * e2
  have h2 := hf.2 (show s / 2 * y ∈ Set.Ioi 0 from hp) (show y ∈ Set.Ioi 0 from hy) hpy hl hm hlm
  simp only [smul_eq_mul] at h2
  rw [hcomb] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hl.le
  have e3 : (1 - s) * f 0 + s * f y = (1 - s) / (1 - s / 2) * ((1 - s / 2) * f 0 + s / 2 * f y)
      + (s / 2) / (1 - s / 2) * f y := by
    linear_combination (-f 0) * e1 + (-f y) * e2
  linarith
theorem D2_sconc_Ici {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ioi 0) f)
    (hc : ContinuousWithinAt f (Set.Ici 0) 0) : StrictConcaveOn ℝ (Set.Ici 0) f := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases (Set.mem_Ici.1 hx).lt_or_eq with hx' | hx'
  · rcases (Set.mem_Ici.1 hy).lt_or_eq with hy' | hy'
    · have := hf.2 (show x ∈ Set.Ioi 0 from hx') (show y ∈ Set.Ioi 0 from hy') hxy ha hb hab
      simpa [smul_eq_mul] using this
    · rw [← hy']
      have := D2_conc_end_strict hf hc hx' ha (by linarith : a < 1)
      have hb' : b = 1 - a := by linarith
      rw [hb']
      simp only [mul_zero, add_zero]
      linarith
  · rw [← hx'] at hxy ⊢
    have hy' : 0 < y := lt_of_le_of_ne hy hxy
    have := D2_conc_end_strict hf hc hy' hb (by linarith : b < 1)
    have ha' : a = 1 - b := by linarith
    rw [ha']
    simp only [mul_zero, zero_add]
    linarith
theorem D2_S (hH : Hyp M i domU U) (hn : WGood M i domU U n) (ρ' : ProbabilityMeasure EY)
    {w w' : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w') (hb : Wb M i domU U n w ρ' ≠ ⊥)
    (hb' : Wb M i domU U n w' ρ' ≠ ⊥) :
    ∃ S : Set ℝ, w ∈ S ∧ w' ∈ S ∧ Convex ℝ S ∧ (∀ u ∈ S, 0 ≤ u ∧ Wb M i domU U n u ρ' ≠ ⊥) ∧
      StrictConcaveOn ℝ S (fun u => (Wb M i domU U n u ρ').toReal) := by
  have hIoi : StrictConcaveOn ℝ (Set.Ioi 0) (fun u => (Wb M i domU U n u ρ').toReal) := by
    have h0 := (hn.conc ρ').subset (fun u hu => D2_pos_mem hH hu) (convex_Ioi 0)
    refine h0.congr (fun u hu => ?_)
    have hu' : 0 < u := hu
    simp [Wb, hu']
  have hposne : ∀ u, 0 < u → Wb M i domU U n u ρ' ≠ ⊥ := by
    intro u hu
    simp only [Wb, hu, if_true]
    exact (hn.fin u (D2_pos_mem hH hu) ρ').1
  have hW0 : Wb M i domU U n 0 ρ' = c0 domU U := by simp [Wb]
  by_cases hc0 : c0 domU U = ⊥
  · have hpos : ∀ v, 0 ≤ v → Wb M i domU U n v ρ' ≠ ⊥ → 0 < v := by
      intro v hv hvb
      rcases hv.lt_or_eq with h | h
      · exact h
      · rw [← h, hW0] at hvb; exact absurd hc0 hvb
    exact ⟨Set.Ioi 0, hpos w hw hb, hpos w' hw' hb', convex_Ioi 0,
      fun u hu => ⟨le_of_lt hu, hposne u hu⟩, hIoi⟩
  · refine ⟨Set.Ici 0, hw, hw', convex_Ici 0, fun u hu => ⟨hu, ?_⟩, ?_⟩
    · rcases (Set.mem_Ici.1 hu).lt_or_eq with h | h
      · exact hposne u h
      · rw [← h, hW0]; exact hc0
    · refine D2_sconc_Ici hIoi ?_
      have hcw := D2_Wb_cont hH hn ρ' (le_refl (0 : ℝ))
      unfold ContinuousWithinAt at hcw ⊢
      have ht : Wb M i domU U n 0 ρ' ≠ ⊤ := D2_Wb_ne_top hH hn (le_refl 0) ρ'
      have hb0 : Wb M i domU U n 0 ρ' ≠ ⊥ := by rw [hW0]; exact hc0
      exact (EReal.tendsto_toReal ht hb0).comp hcw
theorem D2_pt (hH : Hyp M i domU U) (hn : WGood M i domU U n) (ρ' : ProbabilityMeasure EY)
    {w w' : ℝ} (hw : 0 ≤ w) (hw' : 0 ≤ w') (hb : Wb M i domU U n w ρ' ≠ ⊥)
    (hb' : Wb M i domU U n w' ρ' ≠ ⊥) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Wb M i domU U n ((1 - t) * w + t * w') ρ' ≠ ⊥ ∧
      (1 - t) * (Wb M i domU U n w ρ').toReal + t * (Wb M i domU U n w' ρ').toReal ≤
        (Wb M i domU U n ((1 - t) * w + t * w') ρ').toReal ∧
      (w ≠ w' → 0 < t → t < 1 →
        (1 - t) * (Wb M i domU U n w ρ').toReal + t * (Wb M i domU U n w' ρ').toReal <
          (Wb M i domU U n ((1 - t) * w + t * w') ρ').toReal) := by
  obtain ⟨S, hwS, hw'S, hSc, hSprop, hSconc⟩ := D2_S hH hn ρ' hw hw' hb hb'
  have hmem : (1 - t) * w + t * w' ∈ S := by
    simpa [smul_eq_mul] using hSc hwS hw'S (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  refine ⟨(hSprop _ hmem).2, ?_, ?_⟩
  · have := hSconc.concaveOn.2 hwS hw'S (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
    simpa [smul_eq_mul] using this
  · intro hne ht0' ht1'
    have := hSconc.2 hwS hw'S hne (by linarith : (0 : ℝ) < 1 - t) ht0' (by ring)
    simpa [smul_eq_mul] using this
theorem D2_ae_ne_bot {μ : Measure (Fin d → ℝ)} {f : (Fin d → ℝ) → EReal} (hf : Measurable f)
    (h : eint μ f ≠ ⊥) : ∀ᵐ z ∂μ, f z ≠ ⊥ := by
  unfold BauerleRiederMDP.RegimeSwitching.eint at h
  have hN : ∫⁻ z, (-f z).toENNReal ∂μ ≠ ⊤ := by
    intro hN
    apply h
    rw [hN]
    simp
  have hm : Measurable (fun z => (-f z).toENNReal) :=
    (continuous_neg.measurable.comp hf).ereal_toENNReal
  filter_upwards [ae_lt_top hm hN] with z hz
  intro hbot
  rw [hbot] at hz
  simp at hz
noncomputable def D2_F (M : Market EY d) (i : ℝ) (domU : Set ℝ) (U : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (ρ : ProbabilityMeasure EY) (a : Fin d → ℝ) (z : Fin d → ℝ) : EReal :=
  Wb M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z)
theorem D2_Qb_eq (x : ℝ) (ρ : ProbabilityMeasure EY) (a : Fin d → ℝ) :
    Qb M i domU U n x ρ a = eint (pred M ρ) (D2_F M i domU U n x ρ a) := rfl
theorem D2_pack (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x : ℝ} (hx : 0 ≤ x)
    {a : Fin d → ℝ} (ha : a ∈ Dbar M x) (ρ : ProbabilityMeasure EY)
    (hfa : Qb M i domU U n x ρ a ≠ ⊥) :
    Integrable (fun z => (D2_F M i domU U n x ρ a z).toReal) (pred M ρ) ∧
      (∀ᵐ z ∂pred M ρ, D2_F M i domU U n x ρ a z ≠ ⊥ ∧ 0 ≤ x + a ⬝ᵥ z) ∧
      Qb M i domU U n x ρ a = ((∫ z, (D2_F M i domU U n x ρ a z).toReal ∂pred M ρ : ℝ) : EReal) := by
  obtain ⟨A1, B, hB, hub⟩ := D2_Wb_ub hH hn
  obtain ⟨K, hK0, hmom⟩ := exists_moment hH
  have hi1 := D2_one_add_pos hH
  have hFm : Measurable (D2_F M i domU U n x ρ a) := D2_meas_F hH hn x ρ a
  have hbot : ∀ᵐ z ∂pred M ρ, D2_F M i domU U n x ρ a z ≠ ⊥ := D2_ae_ne_bot hFm hfa
  have hpos := ae_pred_of_mem_Dbar ρ ha
  have hreal : ∀ᵐ z ∂pred M ρ,
      D2_F M i domU U n x ρ a z = ((D2_F M i domU U n x ρ a z).toReal : EReal) := by
    filter_upwards [hbot, hpos] with z h1 h2
    exact (EReal.coe_toReal (D2_Wb_ne_top hH hn (mul_nonneg hi1.le h2) _) h1).symm
  have hAint : Integrable (fun z : Fin d → ℝ =>
      (A1 + B * (1 + i) * x) + (B * (1 + i) * d * ‖a‖) * ‖z‖) (pred M ρ) :=
    (integrable_const _).add ((D2_integrable_norm (lintegral_norm_pred_le hmom ρ)).const_mul _)
  have hle : ∀ᵐ z ∂pred M ρ, (D2_F M i domU U n x ρ a z).toReal ≤
      (A1 + B * (1 + i) * x) + (B * (1 + i) * d * ‖a‖) * ‖z‖ := by
    filter_upwards [hbot, hpos] with z h1 h2
    have h3 := hub _ (mul_nonneg hi1.le h2) (M.Phi ρ z)
    have h4 := EReal.toReal_le_toReal h3 h1 (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at h4
    have h5 := dot_le_norm a z
    have h6 : B * ((1 + i) * (x + a ⬝ᵥ z)) ≤ B * ((1 + i) * (x + d * ‖a‖ * ‖z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hi1.le) hB
    have h7 : D2_F M i domU U n x ρ a z = Wb M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z) := rfl
    rw [h7]
    nlinarith
  have hposint : ∫⁻ z, ENNReal.ofReal (D2_F M i domU U n x ρ a z).toReal ∂pred M ρ ≠ ⊤ :=
    ne_top_of_le_ne_top hAint.lintegral_lt_top.ne
      (lintegral_mono_ae (hle.mono fun z h => ENNReal.ofReal_le_ofReal h))
  have hFr : Measurable (fun z => (D2_F M i domU U n x ρ a z).toReal) := hFm.ereal_toReal
  have heq : Qb M i domU U n x ρ a =
      eint (pred M ρ) (fun z => ((D2_F M i domU U n x ρ a z).toReal : EReal)) := by
    rw [D2_Qb_eq]; exact eint_congr_ae hreal
  rw [eint_coe_eq _ hFr.aestronglyMeasurable hposint] at heq
  by_cases hI : Integrable (fun z => (D2_F M i domU U n x ρ a z).toReal) (pred M ρ)
  · rw [if_pos hI] at heq
    exact ⟨hI, hbot.and hpos, heq⟩
  · rw [if_neg hI] at heq
    exact absurd heq hfa
theorem D2_core (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x x' : ℝ} (hx : 0 ≤ x)
    (hx' : 0 ≤ x') {a a' : Fin d → ℝ} (ha : a ∈ Dbar M x) (ha' : a' ∈ Dbar M x')
    (ρ : ProbabilityMeasure EY) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hfa : Qb M i domU U n x ρ a ≠ ⊥) (hfa' : Qb M i domU U n x' ρ a' ≠ ⊥) :
    Qb M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') ≠ ⊥ ∧
    Integrable (fun z => (1 - t) * (D2_F M i domU U n x ρ a z).toReal +
      t * (D2_F M i domU U n x' ρ a' z).toReal) (pred M ρ) ∧
    Integrable (fun z => (D2_F M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') z).toReal)
      (pred M ρ) ∧
    (1 - t) * (Qb M i domU U n x ρ a).toReal + t * (Qb M i domU U n x' ρ a').toReal =
      ∫ z, ((1 - t) * (D2_F M i domU U n x ρ a z).toReal +
        t * (D2_F M i domU U n x' ρ a' z).toReal) ∂pred M ρ ∧
    (Qb M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a')).toReal =
      ∫ z, (D2_F M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') z).toReal ∂pred M ρ ∧
    (∀ᵐ z ∂pred M ρ, (1 - t) * (D2_F M i domU U n x ρ a z).toReal +
        t * (D2_F M i domU U n x' ρ a' z).toReal ≤
        (D2_F M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') z).toReal ∧
      (x + a ⬝ᵥ z ≠ x' + a' ⬝ᵥ z → 0 < t → t < 1 →
        (1 - t) * (D2_F M i domU U n x ρ a z).toReal +
          t * (D2_F M i domU U n x' ρ a' z).toReal <
        (D2_F M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') z).toReal)) := by
  have hi1 := D2_one_add_pos hH
  obtain ⟨hI, hae, hq⟩ := D2_pack hH hn hx ha ρ hfa
  obtain ⟨hI', hae', hq'⟩ := D2_pack hH hn hx' ha' ρ hfa'
  have hxt : 0 ≤ (1 - t) * x + t * x' := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  have hat := Dbar_comb ha ha' ht0 ht1
  have hwid : ∀ z, (1 + i) * (((1 - t) * x + t * x') + ((1 - t) • a + t • a') ⬝ᵥ z) =
      (1 - t) * ((1 + i) * (x + a ⬝ᵥ z)) + t * ((1 + i) * (x' + a' ⬝ᵥ z)) := by
    intro z; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have hpt : ∀ᵐ z ∂pred M ρ,
      D2_F M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') z ≠ ⊥ ∧
      ((1 - t) * (D2_F M i domU U n x ρ a z).toReal + t * (D2_F M i domU U n x' ρ a' z).toReal ≤
        (D2_F M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') z).toReal) ∧
      (x + a ⬝ᵥ z ≠ x' + a' ⬝ᵥ z → 0 < t → t < 1 →
        (1 - t) * (D2_F M i domU U n x ρ a z).toReal +
          t * (D2_F M i domU U n x' ρ a' z).toReal <
        (D2_F M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') z).toReal) := by
    filter_upwards [hae, hae'] with z h1 h2
    have hp := D2_pt hH hn (M.Phi ρ z) (mul_nonneg hi1.le h1.2) (mul_nonneg hi1.le h2.2) h1.1 h2.1
      ht0 ht1
    unfold D2_F
    rw [hwid z]
    refine ⟨hp.1, hp.2.1, fun hne h0 h1' => hp.2.2 ?_ h0 h1'⟩
    intro h
    exact hne (by have := mul_left_cancel₀ hi1.ne' h; linarith)
  have hgI : Integrable (fun z => (1 - t) * (D2_F M i domU U n x ρ a z).toReal +
      t * (D2_F M i domU U n x' ρ a' z).toReal) (pred M ρ) :=
    (hI.const_mul _).add (hI'.const_mul _)
  have hne : Qb M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') ≠ ⊥ := by
    have h1 : eint (pred M ρ) (fun z => (((1 - t) * (D2_F M i domU U n x ρ a z).toReal +
        t * (D2_F M i domU U n x' ρ a' z).toReal : ℝ) : EReal)) ≤
        Qb M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') := by
      rw [D2_Qb_eq]
      apply eint_mono_ae
      filter_upwards [hpt, ae_pred_of_mem_Dbar ρ hat] with z h1 h2
      calc _ ≤ (((D2_F M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') z).toReal : ℝ)
            : EReal) := EReal.coe_le_coe_iff.2 h1.2.1
        _ = _ := EReal.coe_toReal (D2_Wb_ne_top hH hn (mul_nonneg hi1.le h2) _) h1.1
    rw [D2_eint_coe_int hgI] at h1
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
  obtain ⟨hIt, -, hqt⟩ := D2_pack hH hn hxt hat ρ hne
  refine ⟨hne, hgI, hIt, ?_, ?_, hpt.mono fun z h => ⟨h.2.1, h.2.2⟩⟩
  · rw [hq, hq', EReal.toReal_coe, EReal.toReal_coe, integral_add (hI.const_mul _) (hI'.const_mul _),
      integral_const_mul, integral_const_mul]
  · rw [hqt, EReal.toReal_coe]
theorem Qb_concave (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x x' : ℝ} (hx : 0 ≤ x)
    (hx' : 0 ≤ x') {a a' : Fin d → ℝ} (ha : a ∈ Dbar M x) (ha' : a' ∈ Dbar M x')
    (ρ : ProbabilityMeasure EY) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hfa : Qb M i domU U n x ρ a ≠ ⊥) (hfa' : Qb M i domU U n x' ρ a' ≠ ⊥) :
    Qb M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a') ≠ ⊥ ∧
      (1 - t) * (Qb M i domU U n x ρ a).toReal + t * (Qb M i domU U n x' ρ a').toReal ≤
        (Qb M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a')).toReal := by
  obtain ⟨hne, hgI, hIt, hq, hqt, hpt⟩ := D2_core hH hn hx hx' ha ha' ρ ht0 ht1 hfa hfa'
  refine ⟨hne, ?_⟩
  rw [hq, hqt]
  exact integral_mono_ae hgI hIt (hpt.mono fun z h => h.1)
theorem Qb_strict (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x x' : ℝ} (hx : 0 ≤ x)
    (hx' : 0 ≤ x') {a a' : Fin d → ℝ} (ha : a ∈ Dbar M x) (ha' : a' ∈ Dbar M x')
    (ρ : ProbabilityMeasure EY) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hfa : Qb M i domU U n x ρ a ≠ ⊥) (hfa' : Qb M i domU U n x' ρ a' ≠ ⊥)
    (hne : ¬ ∀ᵐ z ∂pred M ρ, x + a ⬝ᵥ z = x' + a' ⬝ᵥ z) :
    (1 - t) * (Qb M i domU U n x ρ a).toReal + t * (Qb M i domU U n x' ρ a').toReal <
      (Qb M i domU U n ((1 - t) * x + t * x') ρ ((1 - t) • a + t • a')).toReal := by
  obtain ⟨-, hgI, hIt, hq, hqt, hpt⟩ :=
    D2_core hH hn hx hx' ha ha' ρ ht0.le ht1.le hfa hfa'
  rw [hq, hqt, ← sub_pos, ← integral_sub hIt hgI]
  have hdiffI := hIt.sub hgI
  rw [integral_pos_iff_support_of_nonneg_ae (hpt.mono fun z h => sub_nonneg.2 h.1) hdiffI]
  have hA : pred M ρ {z | ¬ (x + a ⬝ᵥ z = x' + a' ⬝ᵥ z)} ≠ 0 := fun h => hne (ae_iff.2 h)
  refine pos_iff_ne_zero.2 (fun h0 => hA (le_antisymm ?_ bot_le))
  rw [← h0]
  apply measure_mono_ae
  filter_upwards [hpt] with z hz hzA
  have := hz.2 hzA ht0 ht1
  exact (sub_pos.2 this).ne'
theorem D2_zero_mem_Dbar {x : ℝ} (hx : 0 ≤ x) : (0 : Fin d → ℝ) ∈ Dbar M x :=
  fun _ => Eventually.of_forall (fun z => by simp [hx])
theorem D2_Qb_le_W (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x : ℝ}
    (ρ : ProbabilityMeasure EY) {a : Fin d → ℝ} (ha : a ∈ Dset M i domU x) :
    Qb M i domU U n x ρ a ≤ W M i domU U (n + 1) x ρ := by
  rw [Qb_eq_Qp hH hn ρ ha]
  exact le_iSup₂ (f := fun a (_ : a ∈ Dset M i domU x) => Qp M i (W M i domU U n) x ρ a) a ha
theorem Qb_sup (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x : ℝ} (hx : x ∈ domU)
    (ρ : ProbabilityMeasure EY) :
    ⨆ a ∈ Dbar M x, Qb M i domU U n x ρ a = W M i domU U (n + 1) x ρ := by
  have hx0 := domU_nonneg hH hx
  have hW : W M i domU U (n + 1) x ρ =
      ⨆ a ∈ Dset M i domU x, Qp M i (W M i domU U n) x ρ a := rfl
  apply le_antisymm
  · refine iSup₂_le (fun a ha => ?_)
    rcases hH.hdomU with hIci | hIoi
    · have ha' : a ∈ Dset M i domU x := by rw [Dset_eq_Dbar_of_Ici hH hIci]; exact ha
      exact D2_Qb_le_W hH hn ρ ha'
    · have hxpos : 0 < x := by rw [hIoi] at hx; exact hx
      by_cases hbot : Qb M i domU U n x ρ a = ⊥
      · rw [hbot]; exact bot_le
      have h0D : (0 : Fin d → ℝ) ∈ Dbar M x := D2_zero_mem_Dbar hx0
      have h0bot : Qb M i domU U n x ρ 0 ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (Qb_zero_ge hH hn hx ρ)
      have hWne : W M i domU U (n + 1) x ρ ≠ ⊥ :=
        ne_bot_of_le_ne_bot h0bot (D2_Qb_le_W hH hn ρ (zero_mem_Dset hH hx))
      by_cases hWtop : W M i domU U (n + 1) x ρ = ⊤
      · rw [hWtop]; exact le_top
      have key : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          (1 - t) * (Qb M i domU U n x ρ a).toReal + t * (Qb M i domU U n x ρ 0).toReal ≤
            (W M i domU U (n + 1) x ρ).toReal := by
        intro t ht
        have hc := Qb_concave hH hn hx0 hx0 ha h0D ρ ht.1.le ht.2.le hbot h0bot
        rw [show (1 - t) * x + t * x = x by ring,
          show (1 - t) • a + t • (0 : Fin d → ℝ) = (1 - t) • a by simp] at hc
        have hmem : (1 - t) • a ∈ Dset M i domU x :=
          smul_mem_Dset_of_Dbar hH hxpos ha (by linarith [ht.2]) (by linarith [ht.1])
        exact hc.2.trans (EReal.toReal_le_toReal (D2_Qb_le_W hH hn ρ hmem) hc.1 hWtop)
      have hlim : (Qb M i domU U n x ρ a).toReal ≤ (W M i domU U (n + 1) x ρ).toReal := by
        have hT : Tendsto (fun t : ℝ => (1 - t) * (Qb M i domU U n x ρ a).toReal +
            t * (Qb M i domU U n x ρ 0).toReal) (𝓝[>] 0) (𝓝 ((Qb M i domU U n x ρ a).toReal)) := by
          have hc : Continuous (fun t : ℝ => (1 - t) * (Qb M i domU U n x ρ a).toReal +
              t * (Qb M i domU U n x ρ 0).toReal) := by fun_prop
          have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
          simpa using h
        refine le_of_tendsto hT ?_
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        exact key t ht
      obtain ⟨A, B, _, hbd⟩ := exists_Qb_bound hH hn
      have hQtop : Qb M i domU U n x ρ a ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbd x hx0 a ha ρ)
      calc Qb M i domU U n x ρ a = (((Qb M i domU U n x ρ a).toReal : ℝ) : EReal) :=
            (EReal.coe_toReal hQtop hbot).symm
        _ ≤ (((W M i domU U (n + 1) x ρ).toReal : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hlim
        _ = W M i domU U (n + 1) x ρ := EReal.coe_toReal hWtop hWne
  · rw [hW]
    refine iSup₂_le (fun a ha => ?_)
    rw [← Qb_eq_Qp hH hn ρ ha]
    exact le_iSup₂ (f := fun a (_ : a ∈ Dbar M x) => Qb M i domU U n x ρ a) a
      (Dset_subset_Dbar hH x ha)
theorem exists_max_Qb (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x : ℝ} (hx : x ∈ domU)
    (ρ : ProbabilityMeasure EY) :
    ∃ a ∈ Dbar M x, prj M a = a ∧ Qb M i domU U n x ρ a = W M i domU U (n + 1) x ρ := by
  have hx0 := domU_nonneg hH hx
  have hsup := Qb_sup hH hn hx ρ
  have hSne : ((fun a => Qb M i domU U n x ρ a) '' Dbar M x).Nonempty :=
    ⟨_, 0, D2_zero_mem_Dbar hx0, rfl⟩
  have hsS : sSup ((fun a => Qb M i domU U n x ρ a) '' Dbar M x) = W M i domU U (n + 1) x ρ := by
    rw [← hsup, sSup_image]
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hSne (OrderTop.bddAbove _)
  have huS' : ∀ k, ∃ a ∈ Dbar M x, Qb M i domU U n x ρ a = u k := fun k => huS k
  choose a ha hau using huS'
  obtain ⟨C, hC, hprj⟩ := exists_prj_bound hH
  have hb : ∀ k, prj M (a k) ∈ Metric.closedBall (0 : Fin d → ℝ) (C * x) := fun k =>
    mem_closedBall_zero_iff.2 (hprj x hx0 (a k) (ha k))
  obtain ⟨c, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (C * x)).tendsto_subseq hb
  have hbD : ∀ k, prj M (a k) ∈ Dbar M x := fun k => (prj_mem_Dbar_iff M (a k)).2 (ha k)
  have hcD : c ∈ Dbar M x :=
    (isClosed_Dbar M x).mem_of_tendsto hlim (Eventually.of_forall fun k => hbD (φ k))
  have hprjc : prj M c = c := by
    have hcont : Continuous (prj M) := LinearMap.continuous_of_finiteDimensional _
    have h1 : Tendsto (fun k => prj M ((prj M ∘ a ∘ φ) k)) atTop (𝓝 (prj M c)) :=
      (hcont.tendsto c).comp hlim
    have h2 : (fun k => prj M ((prj M ∘ a ∘ φ) k)) = prj M ∘ a ∘ φ := by
      funext k; exact prj_prj M _
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hlim
  have husc := Qb_usc hH hn hx0 ρ (fun k => hbD (φ k)) hlim
  have hconv : Tendsto (fun k => Qb M i domU U n x ρ (prj M (a (φ k)))) atTop
      (𝓝 (W M i domU U (n + 1) x ρ)) := by
    have : (fun k => Qb M i domU U n x ρ (prj M (a (φ k)))) = u ∘ φ := by
      funext k; simp only [Function.comp, Qb_prj, hau]
    rw [this, ← hsS]
    exact hu.comp hφ.tendsto_atTop
  rw [hconv.limsup_eq] at husc
  refine ⟨c, hcD, hprjc, le_antisymm ?_ husc⟩
  rw [← hsup]
  exact le_iSup₂ (f := fun a (_ : a ∈ Dbar M x) => Qb M i domU U n x ρ a) c hcD
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
open BauerleRiederMDP.RegimeSwitching (eint)
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ} {M : Market EY d} {i : ℝ} {domU : Set ℝ}
  {U : ℝ → ℝ} {n : ℕ}
theorem wgood_zero (hH : Hyp M i domU U) : WGood M i domU U 0 := by
  have hW : ∀ x (ρ : ProbabilityMeasure EY), W M i domU U 0 x ρ = ((U x : ℝ) : EReal) :=
    fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ ρ; rw [hW]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · intro x _ ρ; rw [hW]; simp
  · obtain ⟨A, s, hs, h⟩ := U_affine hH
    exact ⟨A, s, hs, fun x hx ρ => by rw [hW]; exact EReal.coe_le_coe_iff.2 (h x hx)⟩
  · have : (fun p : ℝ × ProbabilityMeasure EY => Wt M i domU U 0 p.1 p.2) =
        fun p => ((domU.indicator U p.1 : ℝ) : EReal) := by
      funext p
      simp only [Wt]
      by_cases h : p.1 ∈ domU
      · simp [Set.indicator_of_mem h, hW]
      · simp [Set.indicator_of_notMem h]
    rw [this]
    exact measurable_coe_real_ereal.comp ((measurable_indicator_U hH).comp measurable_fst)
  · intro ρ x hx y hy hxy
    simp only [hW]
    exact EReal.coe_lt_coe_iff.2 (hH.hU.1 hx hy hxy)
  · intro ρ
    refine hH.hU.2.1.congr ?_
    intro x _
    simp [hW]
  · intro ρ
    simp only [hW]
    exact continuous_coe_real_ereal.comp_continuousOn hH.hU.2.2
  · intro ρ
    simp only [hW]
    exact tendsto_U_c0 hH
  · intro _ ρ; rfl
theorem D1_toReal_ge {r : ℝ} {e : EReal} (h : (r : EReal) ≤ e) (ht : e ≠ ⊤) : r ≤ e.toReal := by
  have hb : e ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot r) h
  rw [← EReal.coe_toReal ht hb] at h
  exact EReal.coe_le_coe_iff.1 h
theorem D1_mem_of_pos (hH : Hyp M i domU U) {w : ℝ} (hw : 0 < w) : w ∈ domU := by
  rcases hH.hdomU with h | h <;> rw [h] <;> simp [hw.le, hw]
theorem D1_measurable_dot (x : ℝ) (b : Fin d → ℝ) : Measurable (fun z : Fin d → ℝ => x + b ⬝ᵥ z) := by
  simp only [dotProduct]; fun_prop
theorem D1_measurable_dot0 (b : Fin d → ℝ) : Measurable (fun z : Fin d → ℝ => b ⬝ᵥ z) := by
  simp only [dotProduct]; fun_prop
theorem W_density (hH : Hyp M i domU U) (hn : WGood M i domU U n) {x : ℝ} (hx : 0 < x)
    (ρ : ProbabilityMeasure EY) :
    W M i domU U (n + 1) x ρ = ⨆ q : Fin d → ℚ, ⨆ (_ : (fun k => (q k : ℝ)) ∈ Dset M i domU 1),
      Qp M i (Wt M i domU U n) x ρ (x • fun k => (q k : ℝ)) := by
  have hdef : W M i domU U (n + 1) x ρ =
      ⨆ a ∈ Dset M i domU x, Qp M i (W M i domU U n) x ρ a := rfl
  have hmem : ∀ q : Fin d → ℝ, (x • q ∈ Dset M i domU x ↔ q ∈ Dset M i domU 1) := by
    intro q
    have := smul_mem_Dset_iff hH (x := 1) (t := x) one_pos hx q
    rwa [mul_one] at this
  obtain ⟨A, B, hB, hAB⟩ := exists_Qb_bound hH hn
  apply le_antisymm
  · rw [hdef]
    refine iSup₂_le fun a ha => ?_
    rw [← Qb_eq_Qp hH hn ρ ha]
    have haD : a ∈ Dbar M x := Dset_subset_Dbar hH x ha
    by_cases hbot : Qb M i domU U n x ρ a = ⊥
    · rw [hbot]; exact bot_le
    have htop : Qb M i domU U n x ρ a ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hAB x hx.le a haD ρ)
    set Qa := (Qb M i domU U n x ρ a).toReal with hQa_def
    set L := U ((1 + i) ^ (n + 1) * (x / 2)) with hL_def
    have key : ∀ t : ℝ, 0 < t → t < 1 → (((1 - t) * Qa + t * L : ℝ) : EReal) ≤
        ⨆ q : Fin d → ℚ, ⨆ (_ : (fun k => (q k : ℝ)) ∈ Dset M i domU 1),
          Qp M i (Wt M i domU U n) x ρ (x • fun k => (q k : ℝ)) := by
      intro t ht0 ht1
      set c : ℝ := 1 / (4 * ((d : ℝ) + 1)) with hc
      have hcpos : 0 < c := by positivity
      set p : Fin d → ℝ := fun k => (1 - t) * (x⁻¹ * a k) + t * c with hp
      have hδ : 0 < t * c / 2 := by positivity
      have hq : ∀ k, ∃ r : ℚ, p k - t * c / 2 < r ∧ (r : ℝ) < p k + t * c / 2 :=
        fun k => exists_rat_btwn (by linarith)
      choose q hq1 hq2 using hq
      set β : Fin d → ℝ := fun k => t⁻¹ * ((q k : ℝ) - (1 - t) * (x⁻¹ * a k)) with hβ
      have hβk : ∀ k, c / 2 < β k ∧ β k < 3 * c / 2 := by
        intro k
        have e : β k = c + t⁻¹ * ((q k : ℝ) - p k) := by
          simp only [hβ, hp]; field_simp; ring
        have h1 : -(t * c / 2) < (q k : ℝ) - p k := by linarith [hq1 k]
        have h2 : (q k : ℝ) - p k < t * c / 2 := by linarith [hq2 k]
        have ht' : 0 < t⁻¹ := inv_pos.2 ht0
        have e2 : t⁻¹ * (t * c / 2) = c / 2 := by field_simp
        have i1 := mul_lt_mul_of_pos_left h1 ht'
        have i2 := mul_lt_mul_of_pos_left h2 ht'
        rw [mul_neg, e2] at i1
        rw [e2] at i2
        constructor <;> linarith
      have hβ0 : ∀ k, 0 ≤ β k := fun k => by linarith [(hβk k).1]
      have hβs : ∑ k, β k ≤ 1 / 2 := by
        calc ∑ k, β k ≤ ∑ _k : Fin d, 3 * c / 2 := Finset.sum_le_sum (fun k _ => (hβk k).2.le)
          _ = (d : ℝ) * (3 * c / 2) := by simp
          _ = 3 * d / (8 * (d + 1)) := by rw [hc]; field_simp; ring
          _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      obtain ⟨hbD, hbae⟩ := simplex_mem_Dset hH hx β hβ0 hβs
      set b := x • β with hb
      have hbL : ((L : ℝ) : EReal) ≤ Qb M i domU U n x ρ b := by
        have hae : ∀ᵐ z ∂pred M ρ, z ∈ {z : Fin d → ℝ | x / 2 ≤ x + b ⬝ᵥ z} :=
          ae_pred_of_forall M ρ (measurableSet_le measurable_const (D1_measurable_dot x b)) hbae
        rw [Qb, ← eint_const (pred M ρ) ((L : ℝ) : EReal)]
        apply eint_mono_ae
        filter_upwards [hae] with z hz
        have hi1 : 0 < 1 + i := by linarith [hH.hi]
        have hw0 : 0 < (1 + i) * (x / 2) := by positivity
        have hwz : (1 + i) * (x / 2) ≤ (1 + i) * (x + b ⬝ᵥ z) :=
          mul_le_mul_of_nonneg_left hz hi1.le
        have hmem1 : (1 + i) * (x / 2) ∈ domU := D1_mem_of_pos hH hw0
        have hmem2 : (1 + i) * (x + b ⬝ᵥ z) ∈ domU := D1_mem_of_pos hH (lt_of_lt_of_le hw0 hwz)
        simp only [Wb, if_pos (lt_of_lt_of_le hw0 hwz)]
        calc ((L : ℝ) : EReal) = ((U ((1 + i) ^ n * ((1 + i) * (x / 2))) : ℝ) : EReal) := by
              rw [hL_def, show (1 + i) ^ (n + 1) * (x / 2) = (1 + i) ^ n * ((1 + i) * (x / 2)) by ring]
          _ ≤ W M i domU U n ((1 + i) * (x / 2)) (M.Phi ρ z) := hn.lower _ hmem1 _
          _ ≤ W M i domU U n ((1 + i) * (x + b ⬝ᵥ z)) (M.Phi ρ z) :=
              (hn.mono _).monotoneOn hmem1 hmem2 hwz
      have hbD' : b ∈ Dbar M x := Dset_subset_Dbar hH x hbD
      have hbbot : Qb M i domU U n x ρ b ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hbL
      have hbtop : Qb M i domU U n x ρ b ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) (hAB x hx.le b hbD' ρ)
      obtain ⟨hmixbot, hmix⟩ := Qb_concave hH hn hx.le hx.le haD hbD' ρ ht0.le ht1.le hbot hbbot
      have hmixeq : (1 - t) • a + t • b = x • fun k => (q k : ℝ) := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb, hβ]
        field_simp
        ring
      have hxx : (1 - t) * x + t * x = x := by ring
      rw [hxx, hmixeq] at hmixbot hmix
      have hqD : x • (fun k => (q k : ℝ)) ∈ Dset M i domU x := by
        have := Dset_comb hH ha hbD ht0.le ht1.le
        rwa [hxx, hmixeq] at this
      have hq1D := (hmem _).1 hqD
      have hLle : L ≤ (Qb M i domU U n x ρ b).toReal := D1_toReal_ge hbL hbtop
      have hmixtop : Qb M i domU U n x ρ (x • fun k => (q k : ℝ)) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) (hAB x hx.le _ (Dset_subset_Dbar hH x hqD) ρ)
      calc (((1 - t) * Qa + t * L : ℝ) : EReal)
          ≤ (((Qb M i domU U n x ρ (x • fun k => (q k : ℝ))).toReal : ℝ) : EReal) := by
            apply EReal.coe_le_coe_iff.2
            have := mul_le_mul_of_nonneg_left hLle ht0.le
            linarith
        _ = Qb M i domU U n x ρ (x • fun k => (q k : ℝ)) := EReal.coe_toReal hmixtop hmixbot
        _ = Qp M i (W M i domU U n) x ρ (x • fun k => (q k : ℝ)) := Qb_eq_Qp hH hn ρ hqD
        _ = Qp M i (Wt M i domU U n) x ρ (x • fun k => (q k : ℝ)) := Qp_W_eq_Qp_Wt hH ρ hqD
        _ ≤ _ := le_iSup₂_of_le (f := fun (q : Fin d → ℚ) (_ : (fun k => (q k : ℝ)) ∈ Dset M i domU 1) =>
              Qp M i (Wt M i domU U n) x ρ (x • fun k => (q k : ℝ))) q hq1D le_rfl
    have hQa : Qb M i domU U n x ρ a = (Qa : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hQa]
    have hlim : Tendsto (fun t : ℝ => (((1 - t) * Qa + t * L : ℝ) : EReal)) (𝓝[>] 0)
        (𝓝 (Qa : EReal)) := by
      have hc : Continuous (fun t : ℝ => (1 - t) * Qa + t * L) := by fun_prop
      have := hc.tendsto 0
      simp only [sub_zero, one_mul, zero_mul, add_zero] at this
      exact (continuous_coe_real_ereal.tendsto _).comp (this.mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact key t ht.1 ht.2
  · refine iSup_le fun q => iSup_le fun hq => ?_
    have hq' := (hmem _).2 hq
    rw [← Qp_W_eq_Qp_Wt hH ρ hq', hdef]
    exact le_iSup₂ (f := fun a _ => Qp M i (W M i domU U n) x ρ a) _ hq'
theorem D1_meas_wealth (i : ℝ) (α : Fin d → ℝ) :
    Measurable (fun q : (ℝ × ProbabilityMeasure EY) × (Fin d → ℝ) =>
      (1 + i) * (q.1.1 + (q.1.1 • α) ⬝ᵥ q.2)) := by
  have hc : Continuous (fun q : ℝ × (Fin d → ℝ) => (1 + i) * (q.1 + (q.1 • α) ⬝ᵥ q.2)) := by
    simp only [dotProduct]
    fun_prop
  exact hc.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
theorem measurable_Qp_Wt (hH : Hyp M i domU U) (hn : WGood M i domU U n) (α : Fin d → ℝ) :
    Measurable (fun p : ℝ × ProbabilityMeasure EY =>
      Qp M i (Wt M i domU U n) p.1 p.2 (p.1 • α)) := by
  have hF : Measurable (Function.uncurry (fun (p : ℝ × ProbabilityMeasure EY) (z : Fin d → ℝ) =>
      Wt M i domU U n ((1 + i) * (p.1 + (p.1 • α) ⬝ᵥ z)) (M.Phi p.2 z))) := by
    have h2 : Measurable (fun q : (ℝ × ProbabilityMeasure EY) × (Fin d → ℝ) => M.Phi q.1.2 q.2) :=
      (measurable_Phi M).comp (measurable_fst.snd.prodMk measurable_snd)
    exact hn.meas.comp ((D1_meas_wealth i α).prodMk h2)
  have := measurable_eint_kernel ((predK M).comap Prod.snd measurable_snd) hF
  exact this
theorem wgood_succ (hH : Hyp M i domU U) (hn : WGood M i domU U n) :
    WGood M i domU U (n + 1) := by
  classical
  have hi1 : 0 < 1 + i := by linarith [hH.hi]
  have hdef : ∀ x ρ, W M i domU U (n + 1) x ρ =
      ⨆ a ∈ Dset M i domU x, Qp M i (W M i domU U n) x ρ a := fun _ _ => rfl
  obtain ⟨A, B, hB, hAB⟩ := exists_Qb_bound hH hn
  have hlower : ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
      ((U ((1 + i) ^ (n + 1) * x) : ℝ) : EReal) ≤ W M i domU U (n + 1) x ρ := by
    intro x hx ρ
    rw [← Qb_sup hH hn hx ρ]
    exact le_iSup₂_of_le (f := fun a _ => Qb M i domU U n x ρ a) (0 : Fin d → ℝ)
      (Dset_subset_Dbar hH x (zero_mem_Dset hH hx)) (Qb_zero_ge hH hn hx ρ)
  have hupper : ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
      W M i domU U (n + 1) x ρ ≤ ((A + B * x : ℝ) : EReal) := by
    intro x hx ρ
    rw [← Qb_sup hH hn hx ρ]
    exact iSup₂_le fun a ha => hAB x (domU_nonneg hH hx) a ha ρ
  have hfin : ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
      W M i domU U (n + 1) x ρ ≠ ⊥ ∧ W M i domU U (n + 1) x ρ ≠ ⊤ := fun x hx ρ =>
    ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hlower x hx ρ),
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hupper x hx ρ)⟩
  have hcoe : ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, W M i domU U (n + 1) x ρ =
      (((W M i domU U (n + 1) x ρ).toReal : ℝ) : EReal) := fun x hx ρ =>
    (EReal.coe_toReal (hfin x hx ρ).2 (hfin x hx ρ).1).symm
  have hmono : ∀ ρ : ProbabilityMeasure EY,
      MonotoneOn (fun x => W M i domU U (n + 1) x ρ) domU := by
    intro ρ x hx y hy hxy
    show W M i domU U (n + 1) x ρ ≤ W M i domU U (n + 1) y ρ
    rw [hdef, hdef]
    refine iSup₂_le fun a ha => ?_
    refine le_iSup₂_of_le (f := fun a _ => Qp M i (W M i domU U n) y ρ a) a
      (Dset_mono hH hxy ha) ?_
    unfold Qp
    apply eint_mono_ae
    filter_upwards [ae_pred_of_mem_Dset hH ρ ha, ae_pred_of_mem_Dset hH ρ (Dset_mono hH hxy ha)]
      with z h1 h2
    exact (hn.mono _).monotoneOn h1 h2
      (mul_le_mul_of_nonneg_left (by linarith) hi1.le)
  have hconvex : Convex ℝ domU := by
    rcases hH.hdomU with h | h <;> rw [h]
    exacts [convex_Ici 0, convex_Ioi 0]
  have hconc : ∀ ρ : ProbabilityMeasure EY,
      StrictConcaveOn ℝ domU (fun x => (W M i domU U (n + 1) x ρ).toReal) := by
    intro ρ
    refine ⟨hconvex, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    obtain ⟨ax, haxD, -, hax⟩ := exists_max_Qb hH hn hx ρ
    obtain ⟨ay, hayD, -, hay⟩ := exists_max_Qb hH hn hy ρ
    have hxb : Qb M i domU U n x ρ ax ≠ ⊥ := by rw [hax]; exact (hfin x hx ρ).1
    have hyb : Qb M i domU U n y ρ ay ≠ ⊥ := by rw [hay]; exact (hfin y hy ρ).1
    obtain rfl : a = 1 - b := by linarith
    have hb1 : b < 1 := by linarith
    have hst := Qb_strict hH hn (domU_nonneg hH hx) (domU_nonneg hH hy) haxD hayD ρ hb hb1
      hxb hyb (not_ae_eq_of_ne hH ρ hxy ax ay)
    obtain ⟨hmb, -⟩ := Qb_concave hH hn (domU_nonneg hH hx) (domU_nonneg hH hy) haxD hayD ρ
      hb.le hb1.le hxb hyb
    have hxt : (1 - b) * x + b * y ∈ domU := by
      have := hconvex hx hy (show (0 : ℝ) ≤ 1 - b by linarith) hb.le (by ring)
      simpa [smul_eq_mul] using this
    have hle : Qb M i domU U n ((1 - b) * x + b * y) ρ ((1 - b) • ax + b • ay) ≤
        W M i domU U (n + 1) ((1 - b) * x + b * y) ρ := by
      rw [← Qb_sup hH hn hxt ρ]
      exact le_iSup₂_of_le (f := fun a _ => Qb M i domU U n ((1 - b) * x + b * y) ρ a) _
        (Dbar_comb haxD hayD hb.le hb1.le) le_rfl
    have hle' := EReal.toReal_le_toReal hle hmb (hfin _ hxt ρ).2
    rw [hax, hay] at hst
    simp only [smul_eq_mul]
    linarith
  have hsmono : ∀ ρ : ProbabilityMeasure EY,
      StrictMonoOn (fun x => W M i domU U (n + 1) x ρ) domU := by
    intro ρ x hx y hy hxy
    simp only
    rw [hcoe x hx ρ, hcoe y hy ρ]
    apply EReal.coe_lt_coe_iff.2
    by_contra hcon
    have hle : (W M i domU U (n + 1) x ρ).toReal ≤ (W M i domU U (n + 1) y ρ).toReal :=
      EReal.toReal_le_toReal (hmono ρ hx hy hxy.le) (hfin x hx ρ).1 (hfin y hy ρ).2
    have hm : (1 / 2 : ℝ) * x + (1 / 2) * y ∈ domU := by
      have := hconvex hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (by norm_num)
      simpa [smul_eq_mul] using this
    have hmy : (W M i domU U (n + 1) ((1 / 2 : ℝ) * x + (1 / 2) * y) ρ).toReal ≤
        (W M i domU U (n + 1) y ρ).toReal :=
      EReal.toReal_le_toReal (hmono ρ hm hy (by linarith)) (hfin _ hm ρ).1 (hfin y hy ρ).2
    have := (hconc ρ).2 hx hy hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    linarith
  have hzero : domU = Set.Ici 0 → ∀ ρ : ProbabilityMeasure EY,
      W M i domU U (n + 1) 0 ρ = ((U 0 : ℝ) : EReal) := by
    intro hI ρ
    have h0 : (0 : ℝ) ∈ domU := by rw [hI]; simp
    have hterm : ∀ a ∈ Dset M i domU 0,
        Qp M i (W M i domU U n) 0 ρ a = ((U 0 : ℝ) : EReal) := by
      intro a ha
      have hk : a ∈ kerL M := (mem_Dbar_zero_iff hH a).1 (Dset_subset_Dbar hH 0 ha)
      have hk' : ∀ y, ∀ᵐ z ∂M.QR y, z ∈ {z : Fin d → ℝ | a ⬝ᵥ z = 0} := hk
      have hae : ∀ᵐ z ∂pred M ρ, z ∈ {z : Fin d → ℝ | a ⬝ᵥ z = 0} :=
        ae_pred_of_forall M ρ (measurableSet_eq_fun (D1_measurable_dot0 a)
          measurable_const) hk'
      unfold Qp
      rw [← eint_const (pred M ρ) ((U 0 : ℝ) : EReal)]
      apply eint_congr_ae
      filter_upwards [hae] with z hz
      have hz' : a ⬝ᵥ z = 0 := hz
      rw [hz']
      simp only [add_zero, mul_zero]
      exact hn.zero hI _
    rw [hdef]
    apply le_antisymm
    · exact iSup₂_le fun a ha => (hterm a ha).le
    · exact le_iSup₂_of_le (f := fun a _ => Qp M i (W M i domU U n) 0 ρ a) 0
        (zero_mem_Dset hH h0) (hterm 0 (zero_mem_Dset hH h0)).ge
  have hlim0 : ∀ ρ : ProbabilityMeasure EY,
      Tendsto (fun x => W M i domU U (n + 1) x ρ) (𝓝[>] 0) (𝓝 (c0 domU U)) := by
    intro ρ
    obtain ⟨C, hC, hCb⟩ := exists_dot_bound hH
    obtain ⟨K, hK, hKb⟩ := exists_moment hH
    obtain ⟨A0, B0, hB0, hAB0⟩ := hn.upper
    have hL : Tendsto (fun x => ((U ((1 + i) ^ (n + 1) * x) : ℝ) : EReal)) (𝓝[>] 0)
        (𝓝 (c0 domU U)) := by
      have hpow : 0 < (1 + i) ^ (n + 1) := pow_pos hi1 _
      have : Tendsto (fun x : ℝ => (1 + i) ^ (n + 1) * x) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · have h1 : Tendsto (fun x : ℝ => (1 + i) ^ (n + 1) * x) (𝓝 0) (𝓝 0) := by
            have := (continuous_const_mul ((1 + i) ^ (n + 1))).tendsto (0 : ℝ)
            simpa using this
          exact h1.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos hpow hx
      exact (tendsto_U_c0 hH).comp this
    have hPhi : Measurable (fun z : Fin d → ℝ => M.Phi ρ z) :=
      (measurable_Phi M).comp (measurable_const.prodMk measurable_id)
    have hWG : ∀ x : ℝ, 0 < x → W M i domU U (n + 1) x ρ ≤ eint (pred M ρ)
        (fun z => Wt M i domU U n ((1 + i) * x * (1 + C * ‖z‖)) (M.Phi ρ z)) := by
      intro x hx
      rw [hdef]
      refine iSup₂_le fun a ha => ?_
      rw [Qp_W_eq_Qp_Wt hH ρ ha]
      unfold Qp
      apply eint_mono_ae
      have hCa : ∀ᵐ z ∂pred M ρ, z ∈ {z : Fin d → ℝ | a ⬝ᵥ z ≤ C * x * ‖z‖} :=
        ae_pred_of_forall M ρ (measurableSet_le (D1_measurable_dot0 a)
          (measurable_const.mul measurable_norm)) (hCb x hx.le a (Dset_subset_Dbar hH x ha))
      filter_upwards [ae_pred_of_mem_Dset hH ρ ha, hCa] with z h1 h2
      have h2' : a ⬝ᵥ z ≤ C * x * ‖z‖ := h2
      have hu : 0 < (1 + i) * x * (1 + C * ‖z‖) := by positivity
      have hu' := D1_mem_of_pos hH hu
      simp only [Wt, Set.indicator_of_mem h1, Set.indicator_of_mem hu']
      exact (hn.mono _).monotoneOn h1 hu' (by nlinarith)
    set f : ℕ → (Fin d → ℝ) → EReal := fun k z =>
      Wt M i domU U n ((1 + i) * (1 / ((k : ℝ) + 1)) * (1 + C * ‖z‖)) (M.Phi ρ z) with hf
    have hfpos : ∀ (k : ℕ) (z : Fin d → ℝ), 0 < (1 + i) * (1 / ((k : ℝ) + 1)) * (1 + C * ‖z‖) :=
      fun k z => by positivity
    have hfW : ∀ k z, f k z =
        W M i domU U n ((1 + i) * (1 / ((k : ℝ) + 1)) * (1 + C * ‖z‖)) (M.Phi ρ z) := by
      intro k z
      simp only [hf, Wt, Set.indicator_of_mem (D1_mem_of_pos hH (hfpos k z))]
    have hfm : ∀ k, Measurable (f k) := by
      intro k
      have hw : Measurable (fun z : Fin d → ℝ => (1 + i) * (1 / ((k : ℝ) + 1)) * (1 + C * ‖z‖)) := by
        fun_prop
      exact hn.meas.comp (hw.prodMk hPhi)
    have hanti : ∀ᵐ z ∂pred M ρ, Antitone (fun k => f k z) := by
      refine Filter.Eventually.of_forall fun z k k' hkk => ?_
      simp only [hfW]
      refine (hn.mono _).monotoneOn (D1_mem_of_pos hH (hfpos k' z))
        (D1_mem_of_pos hH (hfpos k z)) ?_
      have h1 : 1 / ((k' : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hkk 1
      have h2 : 0 ≤ (1 + i) * (1 + C * ‖z‖) := by positivity
      nlinarith
    have hlim : ∀ᵐ z ∂pred M ρ, Tendsto (fun k => f k z) atTop (𝓝 (c0 domU U)) := by
      refine Filter.Eventually.of_forall fun z => ?_
      simp only [hfW]
      refine (hn.lim0 (M.Phi ρ z)).comp ?_
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 + i)
        have h2 := h1.mul_const (1 + C * ‖z‖)
        simpa using h2
      · exact Filter.Eventually.of_forall fun k => hfpos k z
    have hfin0 : ∫⁻ z, (f 0 z).toENNReal ∂pred M ρ ≠ ⊤ := by
      have hbd : ∀ z, (f 0 z).toENNReal ≤ ENNReal.ofReal (|A0| + B0 * (1 + i)) +
          ENNReal.ofReal (B0 * (1 + i) * C) * ‖z‖ₑ := by
        intro z
        have hmem := D1_mem_of_pos hH (hfpos 0 z)
        have h1 : f 0 z ≤ ((A0 + B0 * ((1 + i) * (1 / (((0 : ℕ) : ℝ) + 1)) * (1 + C * ‖z‖)) :
            ℝ) : EReal) := by
          rw [hfW]; exact hAB0 _ hmem _
        calc (f 0 z).toENNReal ≤ ENNReal.ofReal
              (A0 + B0 * ((1 + i) * (1 / (((0 : ℕ) : ℝ) + 1)) * (1 + C * ‖z‖))) := by
              have := EReal.toENNReal_le_toENNReal h1
              simpa only [EReal.real_coe_toENNReal] using this
          _ ≤ _ := by
              rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hz := norm_nonneg z
              have := le_abs_self A0
              simp only [Nat.cast_zero, zero_add, div_one, mul_one]
              nlinarith
      refine ne_top_of_le_ne_top ?_ (lintegral_mono hbd)
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_const_mul _ measurable_enorm]
      refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_norm_pred_le hKb ρ)
    have hT := eint_tendsto_of_antitone (pred M ρ) hfm hanti hlim hfin0
    rw [eint_const] at hT
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [(tendsto_order.1 hL).1 a ha, self_mem_nhdsWithin] with x hx hx0
      exact lt_of_lt_of_le hx (hlower x (D1_mem_of_pos hH hx0) ρ)
    · obtain ⟨k, hk⟩ := ((tendsto_order.1 hT).2 b hb).exists
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)] with x hx
      calc W M i domU U (n + 1) x ρ ≤ W M i domU U (n + 1) (1 / ((k : ℝ) + 1)) ρ :=
            hmono ρ (D1_mem_of_pos hH hx.1) (D1_mem_of_pos hH (by positivity)) hx.2.le
        _ ≤ eint (pred M ρ) (f k) := hWG _ (by positivity)
        _ < b := hk
  have hmeas : Measurable (fun p : ℝ × ProbabilityMeasure EY =>
      Wt M i domU U (n + 1) p.1 p.2) := by
    set G : ℝ × ProbabilityMeasure EY → EReal := fun p =>
      ⨆ q : Fin d → ℚ, ⨆ (_ : (fun k => (q k : ℝ)) ∈ Dset M i domU 1),
        Qp M i (Wt M i domU U n) p.1 p.2 (p.1 • fun k => (q k : ℝ)) with hGdef
    have hG : Measurable G := by
      refine Measurable.iSup fun q => ?_
      by_cases hq : (fun k => (q k : ℝ)) ∈ Dset M i domU 1
      · simp only [iSup_pos hq]; exact measurable_Qp_Wt hH hn _
      · simp only [iSup_neg hq]; exact measurable_const
    have heq : (fun p : ℝ × ProbabilityMeasure EY => Wt M i domU U (n + 1) p.1 p.2) =
        fun p => if 0 < p.1 then G p else (if p.1 ∈ domU then ((U 0 : ℝ) : EReal) else 0) := by
      funext p
      by_cases hp : 0 < p.1
      · rw [if_pos hp]
        simp only [Wt, Set.indicator_of_mem (D1_mem_of_pos hH hp)]
        exact W_density hH hn hp p.2
      · rw [if_neg hp]
        by_cases hm : p.1 ∈ domU
        · rw [if_pos hm]
          simp only [Wt, Set.indicator_of_mem hm]
          have h0 : p.1 = 0 := le_antisymm (not_lt.1 hp) (domU_nonneg hH hm)
          have hI : domU = Set.Ici 0 := by
            rcases hH.hdomU with h | h
            · exact h
            · rw [h] at hm; exact absurd hm hp
          rw [h0]; exact hzero hI p.2
        · rw [if_neg hm]; simp only [Wt, Set.indicator_of_notMem hm]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) hG
      (Measurable.ite (measurable_fst (measurableSet_domU hH)) measurable_const measurable_const)
  have hcont : ∀ ρ : ProbabilityMeasure EY,
      ContinuousOn (fun x => W M i domU U (n + 1) x ρ) domU := by
    intro ρ
    have hint : interior domU = Set.Ioi 0 := by
      rcases hH.hdomU with h | h <;> rw [h]
      · exact interior_Ici
      · exact interior_Ioi
    have hg : ContinuousOn (fun x => (W M i domU U (n + 1) x ρ).toReal) (Set.Ioi 0) := by
      have := (hconc ρ).concaveOn.continuousOn_interior
      rwa [hint] at this
    have hcoeCont : ContinuousOn (fun x => (((W M i domU U (n + 1) x ρ).toReal : ℝ) : EReal))
        (Set.Ioi 0) := continuous_coe_real_ereal.comp_continuousOn hg
    intro x hx
    rcases (domU_nonneg hH hx).lt_or_eq with hxpos | hx0
    · have h1 : ContinuousAt (fun x => (((W M i domU U (n + 1) x ρ).toReal : ℝ) : EReal)) x :=
        hcoeCont.continuousAt (Ioi_mem_nhds hxpos)
      have hca : ContinuousAt (fun x => W M i domU U (n + 1) x ρ) x := by
        refine h1.congr ?_
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        exact (hcoe y (D1_mem_of_pos hH hy) ρ).symm
      exact hca.continuousWithinAt
    · subst hx0
      have hI : domU = Set.Ici 0 := by
        rcases hH.hdomU with h | h
        · exact h
        · rw [h] at hx; exact absurd hx (by simp)
      have h3 : ContinuousWithinAt (fun x => W M i domU U (n + 1) x ρ) (Set.Ioi 0) 0 := by
        show Tendsto (fun x => W M i domU U (n + 1) x ρ) (𝓝[>] 0)
          (𝓝 (W M i domU U (n + 1) 0 ρ))
        rw [hzero hI ρ, ← c0_Ici hH hI]
        exact hlim0 ρ
      refine (continuousWithinAt_Ioi_iff_Ici.1 h3).mono ?_
      rw [hI]
  exact ⟨hfin, hlower, ⟨A, B, hB, hupper⟩, hmeas, hsmono, hconc, hcont, hlim0, hzero⟩
theorem wgood (hH : Hyp M i domU U) (n : ℕ) : WGood M i domU U n := by
  induction n with
  | zero => exact wgood_zero hH
  | succ n ih => exact wgood_succ hH ih
theorem D1_lt_add_of_sub_lt {w ε : ℝ} {Q : EReal} (h : ((w - ε : ℝ) : EReal) < Q) :
    (w : EReal) < Q + ((ε : ℝ) : EReal) := by
  induction Q using EReal.rec with
  | bot => exact absurd h not_lt_bot
  | coe q =>
    rw [← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.2 (by have := EReal.coe_lt_coe_iff.1 h; linarith)
  | top => simp
theorem exists_eps_maximizer (hH : Hyp M i domU U) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ × ProbabilityMeasure EY → Fin d → ℝ, Measurable h ∧
      ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, h (x, ρ) ∈ Dset M i domU x ∧
        W M i domU U (n + 1) x ρ ≤ Qp M i (W M i domU U n) x ρ (h (x, ρ)) + ((ε : ℝ) : EReal) := by
  classical
  have hn := wgood hH n
  have hn1 := wgood hH (n + 1)
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin d → ℚ)
  let α : ℕ → Fin d → ℝ := fun k j => (e k j : ℝ)
  let P : ℝ × ProbabilityMeasure EY → ℕ → Prop := fun p k => 0 < p.1 →
    (α k ∈ Dset M i domU 1 ∧ ((((Wt M i domU U (n + 1) p.1 p.2).toReal - ε : ℝ)) : EReal) <
      Qp M i (Wt M i domU U n) p.1 p.2 (p.1 • α k))
  have hex : ∀ p, ∃ k, P p k := by
    intro p
    by_cases hp : 0 < p.1
    · have hxd := D1_mem_of_pos hH hp
      have hWt : Wt M i domU U (n + 1) p.1 p.2 = W M i domU U (n + 1) p.1 p.2 :=
        Set.indicator_of_mem hxd _
      have hfin := hn1.fin p.1 hxd p.2
      set w := (W M i domU U (n + 1) p.1 p.2).toReal with hw
      have hlt : ((w - ε : ℝ) : EReal) < W M i domU U (n + 1) p.1 p.2 := by
        rw [← EReal.coe_toReal hfin.2 hfin.1]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      rw [W_density hH hn hp p.2] at hlt
      obtain ⟨q, hq⟩ := lt_iSup_iff.1 hlt
      obtain ⟨hqD, hq2⟩ := lt_iSup_iff.1 hq
      obtain ⟨k, rfl⟩ := he q
      refine ⟨k, fun _ => ⟨hqD, ?_⟩⟩
      rw [hWt]
      exact hq2
    · exact ⟨0, fun h => absurd h hp⟩
  have hmeasP : ∀ k, MeasurableSet {p | P p k} := by
    intro k
    have : {p | P p k} = {p : ℝ × ProbabilityMeasure EY | 0 < p.1}ᶜ ∪
        ({_p : ℝ × ProbabilityMeasure EY | α k ∈ Dset M i domU 1} ∩
          {p | ((((Wt M i domU U (n + 1) p.1 p.2).toReal - ε : ℝ)) : EReal) <
            Qp M i (Wt M i domU U n) p.1 p.2 (p.1 • α k)}) := by
      ext p
      simp only [P, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
      tauto
    rw [this]
    refine (measurableSet_lt measurable_const measurable_fst).compl.union
      (MeasurableSet.inter (MeasurableSet.const _)
        (measurableSet_lt ?_ (measurable_Qp_Wt hH hn (α k))))
    exact measurable_coe_real_ereal.comp ((measurable_ereal_toReal.comp hn1.meas).sub_const ε)
  let k : ℝ × ProbabilityMeasure EY → ℕ := fun p => Nat.find (hex p)
  have hk : Measurable k := measurable_find hex hmeasP
  have hαk : Measurable (fun p => α (k p)) := (measurable_from_nat (f := α)).comp hk
  refine ⟨fun p => if 0 < p.1 then p.1 • α (k p) else 0, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_fst.smul hαk) measurable_const
  · intro x hx ρ
    by_cases hxp : 0 < x
    · simp only [if_pos hxp]
      obtain ⟨hαD, hlt⟩ := Nat.find_spec (hex (x, ρ)) hxp
      have hD : x • α (k (x, ρ)) ∈ Dset M i domU x := by
        have := (smul_mem_Dset_iff hH (x := 1) (t := x) one_pos hxp (α (k (x, ρ)))).2 hαD
        rwa [mul_one] at this
      refine ⟨hD, ?_⟩
      rw [Qp_W_eq_Qp_Wt hH ρ hD]
      have hWt : Wt M i domU U (n + 1) x ρ = W M i domU U (n + 1) x ρ :=
        Set.indicator_of_mem hx _
      have hfin := hn1.fin x hx ρ
      have hlt' : (((W M i domU U (n + 1) x ρ).toReal - ε : ℝ) : EReal) <
          Qp M i (Wt M i domU U n) x ρ (x • α (k (x, ρ))) := by
        rw [← hWt]; exact hlt
      rw [← EReal.coe_toReal hfin.2 hfin.1]
      exact (D1_lt_add_of_sub_lt hlt').le
    · have hx0 : x = 0 := le_antisymm (not_lt.1 hxp) (domU_nonneg hH hx)
      subst hx0
      have hI : domU = Set.Ici 0 := by
        rcases hH.hdomU with h | h
        · exact h
        · rw [h] at hx; exact absurd hx (by simp)
      simp only [lt_irrefl, if_false]
      refine ⟨zero_mem_Dset hH hx, ?_⟩
      rw [hn1.zero hI ρ]
      have : Qp M i (W M i domU U n) 0 ρ 0 = ((U 0 : ℝ) : EReal) := by
        unfold Qp
        simp only [zero_dotProduct, add_zero, mul_zero]
        rw [show (fun z => W M i domU U n 0 (M.Phi ρ z)) = fun _ => ((U 0 : ℝ) : EReal) from
          funext fun z => hn.zero hI _]
        exact eint_const _ _
      rw [this, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.2 (by linarith)
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ}
theorem E1_init_cons {n : ℕ} (z : Fin d → ℝ) (r : Fin (n + 1) → Fin d → ℝ) :
    Fin.init (Fin.cons z r : Fin (n + 2) → Fin d → ℝ) = Fin.cons z (Fin.init r) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Fin.init]
  · simp [Fin.init]
theorem E1_cons_last {n : ℕ} (z : Fin d → ℝ) (r : Fin (n + 1) → Fin d → ℝ) :
    (Fin.cons z r : Fin (n + 2) → Fin d → ℝ) (Fin.last (n + 1)) = r (Fin.last n) := by
  rw [← Fin.succ_last, Fin.cons_succ]
theorem E1_measurable_cons {n : ℕ} (z : Fin d → ℝ) :
    Measurable (fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ)) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  refine Fin.cases (motive := fun j => Measurable fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ) j) ?_ (fun k => ?_) j
  · simp only [Fin.cons_zero]; exact measurable_const
  · simp only [Fin.cons_succ]; exact measurable_pi_apply k
theorem E1_measurable_init {n : ℕ} :
    Measurable (fun r : Fin (n + 1) → Fin d → ℝ => Fin.init r) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply _)
theorem wealth_cons (i x : ℝ) (φ : (n : ℕ) → (Fin n → Fin d → ℝ) → Fin d → ℝ) (n : ℕ)
    (z : Fin d → ℝ) (r : Fin n → Fin d → ℝ) :
    wealth (fun _ => i) x φ (n + 1) (Fin.cons z r) =
      wealth (fun _ => i) ((1 + i) * (x + φ 0 (fun k => k.elim0) ⬝ᵥ z))
        (fun k r' => φ (k + 1) (Fin.cons z r')) n r := by
  induction n with
  | zero =>
    have h0 : (Fin.init (Fin.cons z r : Fin 1 → Fin d → ℝ)) = (fun k => k.elim0) :=
      funext (fun k => k.elim0)
    simp only [wealth, h0]
    rfl
  | succ n ih =>
    conv_lhs => rw [wealth]
    rw [E1_init_cons, ih, E1_cons_last]
    conv_rhs => rw [wealth]
theorem markovWealth_cons (M : Market EY d) (i x : ℝ) (ρ : ProbabilityMeasure EY)
    (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ) (n : ℕ) (z : Fin d → ℝ)
    (r : Fin n → Fin d → ℝ) :
    markovWealth M (fun _ => i) x ρ f (n + 1) (Fin.cons z r) =
      markovWealth M (fun _ => i) ((1 + i) * (x + f 0 (x, ρ) ⬝ᵥ z)) (M.Phi ρ z)
        (fun k => f (k + 1)) n r := by
  induction n with
  | zero =>
    simp only [markovWealth, Market.filter]
    rfl
  | succ n ih =>
    conv_lhs => rw [markovWealth]
    rw [E1_init_cons, ih, E1_cons_last, filter_cons]
    conv_rhs => rw [markovWealth]
theorem markovWealth_eq_wealth (M : Market EY d) (i : ℕ → ℝ) (x : ℝ)
    (ρ : ProbabilityMeasure EY) (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ) (n : ℕ)
    (r : Fin n → Fin d → ℝ) :
    markovWealth M i x ρ f n r = wealth i x (markovStrategy M i x ρ f) n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [markovWealth, wealth, ← ih]
    rfl
theorem measurable_wealth (i : ℕ → ℝ) (x : ℝ) (φ : (n : ℕ) → (Fin n → Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) (hφ : ∀ k < n, Measurable (φ k)) : Measurable (wealth i x φ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable (wealth i x φ n) := ih (fun k hk => hφ k (by omega))
    have h2 : Measurable (φ n) := hφ n (by omega)
    show Measurable (fun r : Fin (n + 1) → Fin d → ℝ =>
      (1 + i (n + 1)) * (wealth i x φ n (Fin.init r) + φ n (Fin.init r) ⬝ᵥ r (Fin.last n)))
    refine measurable_const.mul ((h1.comp E1_measurable_init).add ?_)
    exact (continuous_fst.dotProduct continuous_snd).measurable.comp
      ((h2.comp E1_measurable_init).prodMk (measurable_pi_apply _))
theorem E1_measurable_markovWealth (M : Market EY d) (i : ℕ → ℝ) (x : ℝ)
    (ρ : ProbabilityMeasure EY) (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ) (n : ℕ)
    (hf : ∀ k < n, Measurable (f k)) : Measurable (markovWealth M i x ρ f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable (markovWealth M i x ρ f n) := ih (fun k hk => hf k (by omega))
    have h2 : Measurable (f n) := hf n (by omega)
    have hfil : Measurable (fun r : Fin n → Fin d → ℝ => M.filter ρ n r) :=
      (measurable_filter M n).comp (measurable_const.prodMk measurable_id)
    show Measurable (fun r : Fin (n + 1) → Fin d → ℝ =>
      (1 + i (n + 1)) * (markovWealth M i x ρ f n (Fin.init r) +
        f n (markovWealth M i x ρ f n (Fin.init r), M.filter ρ n (Fin.init r)) ⬝ᵥ r (Fin.last n)))
    refine measurable_const.mul ((h1.comp E1_measurable_init).add ?_)
    exact (continuous_fst.dotProduct continuous_snd).measurable.comp
      (((h2.comp (h1.prodMk hfil)).comp E1_measurable_init).prodMk (measurable_pi_apply _))
theorem measurable_markovStrategy (M : Market EY d) (i : ℕ → ℝ) (x : ℝ)
    (ρ : ProbabilityMeasure EY) (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ) (n : ℕ)
    (hf : ∀ k ≤ n, Measurable (f k)) : Measurable (markovStrategy M i x ρ f n) := by
  have h1 := E1_measurable_markovWealth M i x ρ f n (fun k hk => hf k hk.le)
  have hfil : Measurable (fun r : Fin n → Fin d → ℝ => M.filter ρ n r) :=
    (measurable_filter M n).comp (measurable_const.prodMk measurable_id)
  exact (hf n le_rfl).comp (h1.prodMk hfil)
open BauerleRiederMDP.RegimeSwitching (eint)
theorem E1_ae_cons (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ)
    {p : (Fin (n + 1) → Fin d → ℝ) → Prop} (h : ∀ᵐ r ∂M.filteredLaw ρ (n + 1), p r) :
    ∀ᵐ z ∂pred M ρ, ∀ᵐ r ∂M.filteredLaw (M.Phi ρ z) n, p (Fin.cons z r) := by
  rw [filteredLaw_succ_cons] at h
  filter_upwards [Measure.ae_ae_of_ae_bind (measurable_consKernel M ρ n).aemeasurable h] with z hz
  exact ae_of_ae_map (E1_measurable_cons z).aemeasurable hz
theorem E1_ae_cons_of (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ)
    {p : (Fin (n + 1) → Fin d → ℝ) → Prop} (hp : MeasurableSet {r | p r})
    (h : ∀ᵐ z ∂pred M ρ, ∀ᵐ r ∂M.filteredLaw (M.Phi ρ z) n, p (Fin.cons z r)) :
    ∀ᵐ r ∂M.filteredLaw ρ (n + 1), p r := by
  rw [filteredLaw_succ_cons, ae_iff]
  have hc : MeasurableSet {r | ¬ p r} := hp.compl
  rw [Measure.bind_apply hc (measurable_consKernel M ρ n).aemeasurable]
  refine (lintegral_congr_ae (h.mono fun z hz => ?_)).trans lintegral_zero
  rw [Measure.map_apply (E1_measurable_cons z) hc]
  exact ae_iff.1 hz
theorem E1_lintegral_cons (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ)
    {g : (Fin (n + 1) → Fin d → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r, g r ∂M.filteredLaw ρ (n + 1) =
      ∫⁻ z, ∫⁻ r, g (Fin.cons z r) ∂M.filteredLaw (M.Phi ρ z) n ∂pred M ρ := by
  rw [filteredLaw_succ_cons, Measure.lintegral_bind (measurable_consKernel M ρ n).aemeasurable
    hg.aemeasurable]
  refine lintegral_congr (fun z => ?_)
  rw [lintegral_map hg (E1_measurable_cons z)]
theorem E1_eint_cons (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ)
    {F : (Fin (n + 1) → Fin d → ℝ) → EReal} (hF : Measurable F)
    (hfin : ∫⁻ r, (F r).toENNReal ∂M.filteredLaw ρ (n + 1) ≠ ⊤) :
    eint (M.filteredLaw ρ (n + 1)) F =
      eint (pred M ρ) (fun z => eint (M.filteredLaw (M.Phi ρ z) n) (fun r => F (Fin.cons z r))) := by
  rw [filteredLaw_succ_cons] at hfin ⊢
  rw [eint_bind _ (measurable_consKernel M ρ n) hF hfin]
  congr 1
  funext z
  rw [eint_map _ (E1_measurable_cons z) hF]
variable {M : Market EY d} {i : ℝ} {domU : Set ℝ} {U : ℝ → ℝ}
theorem E1_adm (hH : Hyp M i domU U) {C K : ℝ} (hC0 : 0 ≤ C) (hK0 : 0 ≤ K)
    (hC : ∀ x : ℝ, 0 ≤ x → ∀ a ∈ Dbar M x, ∀ y, ∀ᵐ z ∂M.QR y, a ⬝ᵥ z ≤ C * x * ‖z‖)
    (hK : ∀ y, ∫⁻ z, ‖z‖ₑ ∂M.QR y ≤ ENNReal.ofReal K) (N : ℕ) :
    ∀ (x : ℝ) (ρ : ProbabilityMeasure EY) (φ : (n : ℕ) → (Fin n → Fin d → ℝ) → Fin d → ℝ),
    (∀ n < N, Measurable (φ n)) →
    (∀ᵐ r ∂M.filteredLaw ρ N, wealth (fun _ => i) x φ N r ∈ domU) →
    x ∈ domU ∧ ∫⁻ r, ENNReal.ofReal (wealth (fun _ => i) x φ N r) ∂M.filteredLaw ρ N ≤
      ENNReal.ofReal (((1 + i) * (1 + C * K)) ^ N * x) := by
  have hi1 : 0 < 1 + i := by linarith [hH.hi]
  induction N with
  | zero =>
    intro x ρ φ _ hT
    obtain ⟨r, hr⟩ := hT.exists
    refine ⟨hr, ?_⟩
    simp [wealth]
  | succ N ih =>
    intro x ρ φ hφ hT
    set a := φ 0 (fun k => k.elim0) with ha_def
    have hφz : ∀ z : Fin d → ℝ, ∀ k < N, Measurable (fun r' : Fin k → Fin d → ℝ => φ (k + 1) (Fin.cons z r')) :=
      fun z k hk => (hφ (k + 1) (by omega)).comp (E1_measurable_cons z)
    have hT' := E1_ae_cons M ρ N hT
    have hIH : ∀ᵐ z ∂pred M ρ, (1 + i) * (x + a ⬝ᵥ z) ∈ domU ∧
        ∫⁻ r, ENNReal.ofReal (wealth (fun _ => i) ((1 + i) * (x + a ⬝ᵥ z))
          (fun k r' => φ (k + 1) (Fin.cons z r')) N r) ∂M.filteredLaw (M.Phi ρ z) N ≤
        ENNReal.ofReal (((1 + i) * (1 + C * K)) ^ N * ((1 + i) * (x + a ⬝ᵥ z))) := by
      filter_upwards [hT'] with z hz
      refine ih _ _ _ (hφz z) ?_
      filter_upwards [hz] with r hr
      rwa [wealth_cons] at hr
    obtain ⟨hx, haD⟩ := mem_domU_of_ae_pred hH ρ x a (hIH.mono fun z hz => hz.1)
    refine ⟨hx, ?_⟩
    have hx0 : 0 ≤ x := domU_nonneg hH hx
    have hdot : ∀ᵐ z ∂pred M ρ, a ⬝ᵥ z ≤ C * x * ‖z‖ := by
      have hm : MeasurableSet {z : Fin d → ℝ | a ⬝ᵥ z ≤ C * x * ‖z‖} :=
        measurableSet_le (continuous_const.dotProduct continuous_id).measurable
          (continuous_const.mul continuous_norm).measurable
      exact ae_pred_of_forall M ρ hm (hC x hx0 a (Dset_subset_Dbar hH x haD))
    have hmw : Measurable (fun r => ENNReal.ofReal (wealth (fun _ => i) x φ (N + 1) r)) :=
      ENNReal.measurable_ofReal.comp (measurable_wealth _ x φ (N + 1) hφ)
    rw [E1_lintegral_cons M ρ N hmw]
    set G := (1 + i) * (1 + C * K) with hG
    have hG0 : 0 ≤ G := mul_nonneg hi1.le (by nlinarith)
    calc ∫⁻ z, ∫⁻ r, ENNReal.ofReal (wealth (fun _ => i) x φ (N + 1) (Fin.cons z r))
          ∂M.filteredLaw (M.Phi ρ z) N ∂pred M ρ
        ≤ ∫⁻ z, ENNReal.ofReal (G ^ N) *
            (ENNReal.ofReal ((1 + i) * x) + ENNReal.ofReal ((1 + i) * C * x) * ‖z‖ₑ)
            ∂pred M ρ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hIH, hdot] with z hz hdz
          simp_rw [wealth_cons]
          refine hz.2.trans ?_
          rw [ENNReal.ofReal_mul (pow_nonneg hG0 _)]
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : (1 + i) * (a ⬝ᵥ z) ≤ (1 + i) * (C * x * ‖z‖) :=
            mul_le_mul_of_nonneg_left hdz hi1.le
          nlinarith
      _ = ENNReal.ofReal (G ^ N) * (ENNReal.ofReal ((1 + i) * x) +
            ENNReal.ofReal ((1 + i) * C * x) * ∫⁻ z, ‖z‖ₑ ∂pred M ρ) := by
          rw [lintegral_const_mul (ENNReal.ofReal (G ^ N))
              (f := fun z => ENNReal.ofReal ((1 + i) * x) + ENNReal.ofReal ((1 + i) * C * x) * ‖z‖ₑ)
              (measurable_const.add (measurable_enorm.const_mul _)),
            lintegral_add_left (f := fun _ => ENNReal.ofReal ((1 + i) * x)) measurable_const,
            lintegral_const_mul _ measurable_enorm,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (G ^ N) * (ENNReal.ofReal ((1 + i) * x) +
            ENNReal.ofReal ((1 + i) * C * x) * ENNReal.ofReal K) := by
          gcongr
          exact lintegral_norm_pred_le hK ρ
      _ = ENNReal.ofReal (G ^ (N + 1) * x) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_mul (pow_nonneg hG0 _)]
          congr 1
          rw [hG]; ring
theorem U_wealth_pos_fin (hH : Hyp M i domU U) (N : ℕ) (x : ℝ) (ρ : ProbabilityMeasure EY)
    (φ : (n : ℕ) → (Fin n → Fin d → ℝ) → Fin d → ℝ) (hφ : ∀ n < N, Measurable (φ n))
    (hT : ∀ᵐ r ∂M.filteredLaw ρ N, wealth (fun _ => i) x φ N r ∈ domU) :
    ∫⁻ r, (((U (wealth (fun _ => i) x φ N r) : ℝ) : EReal)).toENNReal ∂M.filteredLaw ρ N ≠ ⊤ := by
  obtain ⟨C, hC0, hC⟩ := exists_dot_bound hH
  obtain ⟨K, hK0, hK⟩ := exists_moment hH
  obtain ⟨-, hb⟩ := E1_adm hH hC0 hK0 hC hK N x ρ φ hφ hT
  obtain ⟨A, s, hs, hAs⟩ := U_affine hH
  have hmw : Measurable (fun r => ENNReal.ofReal (wealth (fun _ => i) x φ N r)) :=
    ENNReal.measurable_ofReal.comp (measurable_wealth _ x φ N hφ)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal |A| + ENNReal.ofReal s *
      ∫⁻ r, ENNReal.ofReal (wealth (fun _ => i) x φ N r) ∂M.filteredLaw ρ N) ?_ ?_
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)⟩
  · calc ∫⁻ r, (((U (wealth (fun _ => i) x φ N r) : ℝ) : EReal)).toENNReal ∂M.filteredLaw ρ N
        ≤ ∫⁻ r, (ENNReal.ofReal |A| + ENNReal.ofReal s *
            ENNReal.ofReal (wealth (fun _ => i) x φ N r)) ∂M.filteredLaw ρ N := by
          refine lintegral_mono_ae ?_
          filter_upwards [hT] with r hr
          rw [EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul hs]
          refine (ENNReal.ofReal_le_ofReal ((hAs _ hr).trans (add_le_add_left (le_abs_self A) _)
            |>.trans le_rfl)).trans ?_
          have hw0 := domU_nonneg hH hr
          rw [ENNReal.ofReal_add (abs_nonneg A) (mul_nonneg hs hw0)]
      _ = ENNReal.ofReal |A| + ENNReal.ofReal s *
            ∫⁻ r, ENNReal.ofReal (wealth (fun _ => i) x φ N r) ∂M.filteredLaw ρ N := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ hmw, lintegral_const,
            measure_univ, mul_one]
theorem verif (hH : Hyp M i domU U) (N : ℕ) (x : ℝ) (ρ : ProbabilityMeasure EY)
    (φ : (n : ℕ) → (Fin n → Fin d → ℝ) → Fin d → ℝ) (hφ : ∀ n < N, Measurable (φ n))
    (hT : ∀ᵐ r ∂M.filteredLaw ρ N, wealth (fun _ => i) x φ N r ∈ domU) :
    x ∈ domU ∧ eint (M.filteredLaw ρ N)
      (fun r => ((U (wealth (fun _ => i) x φ N r) : ℝ) : EReal)) ≤ W M i domU U N x ρ := by
  induction N generalizing x ρ φ with
  | zero =>
    obtain ⟨r, hr⟩ := hT.exists
    refine ⟨hr, ?_⟩
    have : (fun r : Fin 0 → Fin d → ℝ => ((U (wealth (fun _ => i) x φ 0 r) : ℝ) : EReal)) =
        fun _ => ((U x : ℝ) : EReal) := rfl
    rw [this, eint_const]
    rfl
  | succ N ih =>
    set a := φ 0 (fun k => k.elim0) with ha_def
    have hφz : ∀ z : Fin d → ℝ, ∀ k < N, Measurable (fun r' : Fin k → Fin d → ℝ => φ (k + 1) (Fin.cons z r')) :=
      fun z k hk => (hφ (k + 1) (by omega)).comp (E1_measurable_cons z)
    have hT' := E1_ae_cons M ρ N hT
    have hIH : ∀ᵐ z ∂pred M ρ, (∀ᵐ r ∂M.filteredLaw (M.Phi ρ z) N, wealth (fun _ => i)
          ((1 + i) * (x + a ⬝ᵥ z)) (fun k r' => φ (k + 1) (Fin.cons z r')) N r ∈ domU) ∧
        (1 + i) * (x + a ⬝ᵥ z) ∈ domU ∧
        eint (M.filteredLaw (M.Phi ρ z) N) (fun r => ((U (wealth (fun _ => i)
          ((1 + i) * (x + a ⬝ᵥ z)) (fun k r' => φ (k + 1) (Fin.cons z r')) N r) : ℝ) : EReal)) ≤
        W M i domU U N ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z) := by
      filter_upwards [hT'] with z hz
      have hz' : ∀ᵐ r ∂M.filteredLaw (M.Phi ρ z) N, wealth (fun _ => i)
          ((1 + i) * (x + a ⬝ᵥ z)) (fun k r' => φ (k + 1) (Fin.cons z r')) N r ∈ domU := by
        filter_upwards [hz] with r hr
        rwa [wealth_cons] at hr
      exact ⟨hz', ih _ _ _ (hφz z) hz'⟩
    obtain ⟨hx, haD⟩ := mem_domU_of_ae_pred hH ρ x a (hIH.mono fun z hz => hz.2.1)
    refine ⟨hx, ?_⟩
    have hUt : Measurable (domU.indicator U) := measurable_indicator_U hH
    have hmw := measurable_wealth (fun _ => i) x φ (N + 1) hφ
    have hF : Measurable (fun r => ((domU.indicator U (wealth (fun _ => i) x φ (N + 1) r) : ℝ) : EReal)) :=
      (hUt.comp hmw).coe_real_ereal
    have hcongr : ∀ᵐ r ∂M.filteredLaw ρ (N + 1),
        ((U (wealth (fun _ => i) x φ (N + 1) r) : ℝ) : EReal) =
          ((domU.indicator U (wealth (fun _ => i) x φ (N + 1) r) : ℝ) : EReal) := by
      filter_upwards [hT] with r hr
      rw [Set.indicator_of_mem hr]
    have hfin : ∫⁻ r, (((domU.indicator U (wealth (fun _ => i) x φ (N + 1) r) : ℝ) : EReal)).toENNReal
        ∂M.filteredLaw ρ (N + 1) ≠ ⊤ := by
      have h2 : ∫⁻ r, (((U (wealth (fun _ => i) x φ (N + 1) r) : ℝ) : EReal)).toENNReal
          ∂M.filteredLaw ρ (N + 1) = ∫⁻ r, (((domU.indicator U (wealth (fun _ => i) x φ (N + 1) r) : ℝ) : EReal)).toENNReal
          ∂M.filteredLaw ρ (N + 1) := lintegral_congr_ae (hcongr.mono fun r hr => by simp only [hr])
      rw [← h2]
      exact U_wealth_pos_fin hH (N + 1) x ρ φ hφ hT
    rw [eint_congr_ae hcongr, E1_eint_cons M ρ N hF hfin]
    calc eint (pred M ρ) (fun z => eint (M.filteredLaw (M.Phi ρ z) N)
          (fun r => ((domU.indicator U (wealth (fun _ => i) x φ (N + 1) (Fin.cons z r)) : ℝ) : EReal)))
        ≤ Qp M i (W M i domU U N) x ρ a := by
          unfold Qp
          refine eint_mono_ae ?_
          filter_upwards [hIH] with z hz
          refine le_trans (le_of_eq ?_) hz.2.2
          refine eint_congr_ae ?_
          filter_upwards [hz.1] with r hr
          rw [wealth_cons, Set.indicator_of_mem hr]
      _ ≤ W M i domU U (N + 1) x ρ := by
          show _ ≤ ⨆ a ∈ Dset M i domU x, Qp M i (W M i domU U N) x ρ a
          exact le_iSup₂ (f := fun a _ => Qp M i (W M i domU U N) x ρ a) a haD
theorem E1_markov_ae (hH : Hyp M i domU U) (N : ℕ) :
    ∀ (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ),
    (∀ k < N, Measurable (f k) ∧
      ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, f k (x, ρ) ∈ Dset M i domU x) →
    ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
      ∀ᵐ r ∂M.filteredLaw ρ N, markovWealth M (fun _ => i) x ρ f N r ∈ domU := by
  induction N with
  | zero =>
    intro f _ x hx ρ
    exact Filter.Eventually.of_forall (fun _ => hx)
  | succ N ih =>
    intro f hf x hx ρ
    have hm : MeasurableSet {r | markovWealth M (fun _ => i) x ρ f (N + 1) r ∈ domU} :=
      (E1_measurable_markovWealth M _ x ρ f (N + 1) (fun k hk => (hf k hk).1))
        (measurableSet_domU hH)
    refine E1_ae_cons_of M ρ N hm ?_
    filter_upwards [ae_pred_of_mem_Dset hH ρ ((hf 0 (by omega)).2 x hx ρ)] with z hz
    simp_rw [markovWealth_cons]
    exact ih (fun k => f (k + 1)) (fun k hk => hf (k + 1) (by omega)) _ hz _
theorem markov_admissible (hH : Hyp M i domU U) (N : ℕ)
    (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ)
    (hf : ∀ k < N, Measurable (f k) ∧
      ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, f k (x, ρ) ∈ Dset M i domU x)
    {x : ℝ} (hx : x ∈ domU) (ρ : ProbabilityMeasure EY) :
    (∀ k < N, Measurable (markovStrategy M (fun _ => i) x ρ f k)) ∧
      ∀ᵐ r ∂M.filteredLaw ρ N, wealth (fun _ => i) x (markovStrategy M (fun _ => i) x ρ f) N r ∈ domU := by
  refine ⟨fun k hk => measurable_markovStrategy M _ x ρ f k (fun j hj => (hf j (by omega)).1), ?_⟩
  filter_upwards [E1_markov_ae hH N f hf x hx ρ] with r hr
  rwa [← markovWealth_eq_wealth]
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
open BauerleRiederMDP.RegimeSwitching (eint)
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ} {M : Market EY d} {i : ℝ} {domU : Set ℝ}
  {U : ℝ → ℝ}
theorem E2_measurable_cons (n : ℕ) (z : Fin d → ℝ) :
    Measurable (fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ)) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; exact measurable_const
  · simp only [Fin.cons_succ]; exact measurable_pi_apply j
noncomputable def E2_consK (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    Kernel (Fin d → ℝ) (Fin (n + 1) → Fin d → ℝ) :=
  ⟨fun z => (M.filteredLaw (M.Phi ρ z) n).map
      (fun r : Fin n → Fin d → ℝ => (Fin.cons z r : Fin (n + 1) → Fin d → ℝ)),
    measurable_consKernel M ρ n⟩
instance E2_consK_markov (M : Market EY d) (ρ : ProbabilityMeasure EY) (n : ℕ) :
    IsMarkovKernel (E2_consK M ρ n) :=
  ⟨fun z => Measure.isProbabilityMeasure_map (E2_measurable_cons n z).aemeasurable⟩
theorem E2_ennreal_arith (A A' B B' : ℝ≥0∞) (C : ℝ) (hC : 0 ≤ C) (hA : A ≠ ⊤)
    (h : A' + B = A + B' + ENNReal.ofReal C) : (A' : EReal) - B' ≤ (A : EReal) - B + C := by
  by_cases hB' : B' = ⊤
  · subst hB'; simp
  have hB : B ≠ ⊤ := by
    rintro rfl
    rw [add_top] at h
    exact (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hA, hB'⟩, ENNReal.ofReal_ne_top⟩) h.symm
  have hA' : A' ≠ ⊤ := by
    intro hA'; rw [hA', top_add] at h
    exact (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hA, hB'⟩, ENNReal.ofReal_ne_top⟩) h.symm
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hA' hB, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hA, hB'⟩)
    ENNReal.ofReal_ne_top, ENNReal.toReal_add hA hB', ENNReal.toReal_ofReal hC] at hr
  rw [← EReal.coe_ennreal_toReal hA', ← EReal.coe_ennreal_toReal hB',
    ← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB]
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith
theorem E2_toENNReal_identity (x : EReal) {c : ℝ} (hc : 0 ≤ c) :
    (x + c).toENNReal + (-x).toENNReal =
      x.toENNReal + (-(x + c)).toENNReal + ENNReal.ofReal c := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg]
    simp only [EReal.real_coe_toENNReal]
    rcases le_or_gt 0 x with h | h
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -x ≤ 0),
        ENNReal.ofReal_of_nonpos (by linarith : -(x + c) ≤ 0), add_zero, add_zero,
        ENNReal.ofReal_add h hc]
    · rcases le_or_gt 0 (x + c) with h' | h'
      · rw [ENNReal.ofReal_of_nonpos (by linarith : x ≤ 0),
          ENNReal.ofReal_of_nonpos (by linarith : -(x + c) ≤ 0), zero_add, zero_add,
          ← ENNReal.ofReal_add h' (by linarith)]
        congr 1; ring
      · rw [ENNReal.ofReal_of_nonpos (by linarith : x + c ≤ 0),
          ENNReal.ofReal_of_nonpos (by linarith : x ≤ 0), zero_add, zero_add,
          ← ENNReal.ofReal_add (by linarith) hc]
        congr 1; ring
theorem E2_eint_add_const_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → EReal} (hg : Measurable g) {c : ℝ} (hc : 0 ≤ c)
    (hpos : ∫⁻ ω, (g ω).toENNReal ∂μ ≠ ⊤) :
    eint μ (fun ω => g ω + (c : EReal)) ≤ eint μ g + (c : EReal) := by
  have hmono : Monotone (fun x : EReal => x + (c : EReal)) := fun a b h => add_le_add_left h _
  have hm : Measurable (fun ω => g ω + (c : EReal)) := hmono.measurable.comp hg
  have hanti : Antitone (fun x : EReal => -x) := fun a b h => EReal.neg_le_neg_iff.2 h
  have hneg : Measurable (fun x : EReal => -x) := hanti.measurable
  have key : ∫⁻ ω, (g ω + c).toENNReal ∂μ + ∫⁻ ω, (-g ω).toENNReal ∂μ =
      ∫⁻ ω, (g ω).toENNReal ∂μ + ∫⁻ ω, (-(g ω + c)).toENNReal ∂μ + ENNReal.ofReal c := by
    calc ∫⁻ ω, (g ω + c).toENNReal ∂μ + ∫⁻ ω, (-g ω).toENNReal ∂μ
        = ∫⁻ ω, ((g ω + c).toENNReal + (-g ω).toENNReal) ∂μ :=
          (lintegral_add_left hm.ereal_toENNReal _).symm
      _ = ∫⁻ ω, ((g ω).toENNReal + (-(g ω + c)).toENNReal + ENNReal.ofReal c) ∂μ := by
          congr 1; funext ω; exact E2_toENNReal_identity (g ω) hc
      _ = _ := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_add_left hg.ereal_toENNReal]
          simp
  unfold eint
  exact E2_ennreal_arith _ _ _ _ c hc hpos key
theorem E2_pos_fin (hH : Hyp M i domU U) (n : ℕ) {x : ℝ} (hx : x ∈ domU)
    (ρ : ProbabilityMeasure EY) {a : Fin d → ℝ} (ha : a ∈ Dset M i domU x) :
    ∫⁻ z, (Wt M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z)).toENNReal ∂pred M ρ ≠ ⊤ := by
  obtain ⟨A, B, hB, hup⟩ := (wgood hH n).upper
  obtain ⟨C, hC, hCb⟩ := exists_dot_bound hH
  obtain ⟨K, hK, hKm⟩ := exists_moment hH
  have hx0 := domU_nonneg hH hx
  have hi := hH.hi
  have h1 : ∀ᵐ z ∂pred M ρ, (1 + i) * (x + a ⬝ᵥ z) ∈ domU := ae_pred_of_mem_Dset hH ρ ha
  have hmeasS : MeasurableSet {z : Fin d → ℝ | a ⬝ᵥ z ≤ C * x * ‖z‖} :=
    measurableSet_le (continuous_const.dotProduct continuous_id).measurable
      (continuous_const.mul continuous_norm).measurable
  have h2 : ∀ᵐ z ∂pred M ρ, z ∈ {z : Fin d → ℝ | a ⬝ᵥ z ≤ C * x * ‖z‖} :=
    ae_pred_of_forall M ρ hmeasS (hCb x hx0 a (Dset_subset_Dbar hH x ha))
  set α : ℝ := A + B * (1 + i) * x
  set β : ℝ := B * (1 + i) * C * x
  have hβ : 0 ≤ β := by positivity
  have hle : ∀ᵐ z ∂pred M ρ,
      (Wt M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z)).toENNReal ≤
        ENNReal.ofReal α + ENNReal.ofReal β * ‖z‖ₑ := by
    filter_upwards [h1, h2] with z hz1 hz2
    rw [Wt, Set.indicator_of_mem hz1]
    refine (EReal.toENNReal_le_toENNReal (hup _ hz1 _)).trans ?_
    rw [EReal.real_coe_toENNReal, ← ofReal_norm, ← ENNReal.ofReal_mul hβ]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le)
    have : B * ((1 + i) * (x + a ⬝ᵥ z)) ≤ B * ((1 + i) * (x + C * x * ‖z‖)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    simp only [α, β]; nlinarith
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hle)
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ measurable_enorm]
  refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
  · simp
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_norm_pred_le hKm ρ)
theorem markov_ge (hH : Hyp M i domU U) (N : ℕ) (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ k < N, Measurable (f k) ∧ ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
      f k (x, ρ) ∈ Dset M i domU x ∧
        W M i domU U (N - k) x ρ ≤
          Qp M i (W M i domU U (N - k - 1)) x ρ (f k (x, ρ)) + ((ε : ℝ) : EReal)) :
    ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
      W M i domU U N x ρ ≤ eint (M.filteredLaw ρ N)
        (fun r => ((U (markovWealth M (fun _ => i) x ρ f N r) : ℝ) : EReal)) +
          (((N : ℝ) * ε : ℝ) : EReal) := by
  induction N generalizing f with
  | zero =>
    intro x hx ρ
    have h0 : M.filteredLaw ρ 0 = Measure.dirac (fun k : Fin 0 => k.elim0) := rfl
    rw [h0, eint_dirac]
    simp only [Nat.cast_zero, zero_mul, EReal.coe_zero, add_zero]
    rfl
  | succ N ih =>
    intro x hx ρ
    have hadm : ∀ k < N + 1, Measurable (f k) ∧
        ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, f k (x, ρ) ∈ Dset M i domU x :=
      fun k hk => ⟨(hf k hk).1, fun x hx ρ => ((hf k hk).2 x hx ρ).1⟩
    have hf' : ∀ k < N, Measurable ((fun k => f (k + 1)) k) ∧
        ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
          (fun k => f (k + 1)) k (x, ρ) ∈ Dset M i domU x ∧
            W M i domU U (N - k) x ρ ≤
              Qp M i (W M i domU U (N - k - 1)) x ρ ((fun k => f (k + 1)) k (x, ρ)) +
                ((ε : ℝ) : EReal) := by
      intro k hk
      have h := hf (k + 1) (by omega)
      have e1 : N + 1 - (k + 1) = N - k := by omega
      rw [e1] at h
      exact h
    have hadm' : ∀ k < N, Measurable ((fun k => f (k + 1)) k) ∧
        ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, (fun k => f (k + 1)) k (x, ρ) ∈ Dset M i domU x :=
      fun k hk => ⟨(hf' k hk).1, fun x hx ρ => ((hf' k hk).2 x hx ρ).1⟩
    obtain ⟨hms, hae⟩ := markov_admissible hH (N + 1) f hadm hx ρ
    have hmw : Measurable (markovWealth M (fun _ => i) x ρ f (N + 1)) := by
      have : markovWealth M (fun _ => i) x ρ f (N + 1) =
          wealth (fun _ => i) x (markovStrategy M (fun _ => i) x ρ f) (N + 1) :=
        funext (markovWealth_eq_wealth M _ x ρ f (N + 1))
      rw [this]; exact measurable_wealth _ x _ (N + 1) hms
    set G : (Fin (N + 1) → Fin d → ℝ) → EReal :=
      fun r => ((domU.indicator U (markovWealth M (fun _ => i) x ρ f (N + 1) r) : ℝ) : EReal)
      with hGdef
    have hG : Measurable G := measurable_coe_real_ereal.comp ((measurable_indicator_U hH).comp hmw)
    have hFG : ∀ᵐ r ∂M.filteredLaw ρ (N + 1),
        ((U (markovWealth M (fun _ => i) x ρ f (N + 1) r) : ℝ) : EReal) = G r := by
      filter_upwards [hae] with r hr
      rw [← markovWealth_eq_wealth] at hr
      simp only [G, Set.indicator_of_mem hr]
    have hposF := U_wealth_pos_fin hH (N + 1) x ρ _ hms hae
    simp_rw [← markovWealth_eq_wealth] at hposF
    have hposG : ∫⁻ r, (G r).toENNReal ∂M.filteredLaw ρ (N + 1) ≠ ⊤ := by
      have h := lintegral_congr_ae (hFG.mono fun r hr => congrArg EReal.toENNReal hr)
      rw [← h]; exact hposF
    set κ := E2_consK M ρ N with hκ
    have hbind : M.filteredLaw ρ (N + 1) = (pred M ρ).bind (fun z => κ z) :=
      filteredLaw_succ_cons M ρ N
    set g : (Fin d → ℝ) → EReal := fun z => eint (κ z) G with hgdef
    have hgm : Measurable g := measurable_eint_kernel κ (F := fun _ r => G r) (hG.comp measurable_snd)
    have hval : eint (M.filteredLaw ρ (N + 1))
        (fun r => ((U (markovWealth M (fun _ => i) x ρ f (N + 1) r) : ℝ) : EReal)) =
        eint (pred M ρ) g := by
      rw [eint_congr_ae hFG, hbind]
      exact eint_bind _ κ.measurable hG (by rw [← hbind]; exact hposG)
    have hgpos : ∫⁻ z, (g z).toENNReal ∂pred M ρ ≠ ⊤ := by
      refine ne_top_of_le_ne_top hposG ?_
      rw [hbind, Measure.lintegral_bind κ.measurable.aemeasurable
        (hG.ereal_toENNReal.aemeasurable)]
      refine lintegral_mono (fun z => ?_)
      have := EReal.toENNReal_le_toENNReal (eint_le_lintegral_pos (κ z) G)
      rwa [EReal.toENNReal_coe] at this
    have hinner : ∀ z, (1 + i) * (x + f 0 (x, ρ) ⬝ᵥ z) ∈ domU →
        W M i domU U N ((1 + i) * (x + f 0 (x, ρ) ⬝ᵥ z)) (M.Phi ρ z) ≤
          g z + (((N : ℝ) * ε : ℝ) : EReal) := by
      intro z hz
      refine (ih (fun k => f (k + 1)) hf' _ hz (M.Phi ρ z)).trans (le_of_eq ?_)
      congr 1
      obtain ⟨_, hae'⟩ := markov_admissible hH N (fun k => f (k + 1)) hadm' hz (M.Phi ρ z)
      simp only [g, κ, E2_consK]
      rw [Kernel.coe_mk, eint_map _ (E2_measurable_cons N z) hG]
      apply eint_congr_ae
      filter_upwards [hae'] with r hr
      rw [← markovWealth_eq_wealth] at hr
      simp only [G, markovWealth_cons, Set.indicator_of_mem hr]
    have h0 := ((hf 0 (by omega)).2 x hx ρ).2
    simp only [Nat.sub_zero, Nat.add_sub_cancel] at h0
    have hstep : Qp M i (W M i domU U N) x ρ (f 0 (x, ρ)) ≤
        eint (pred M ρ) (fun z => g z + (((N : ℝ) * ε : ℝ) : EReal)) := by
      apply eint_mono_ae
      filter_upwards [ae_pred_of_mem_Dset hH ρ ((hadm 0 (by omega)).2 x hx ρ)] with z hz
      exact hinner z hz
    have hadd := E2_eint_add_const_le (pred M ρ) hgm (by positivity : (0 : ℝ) ≤ N * ε) hgpos
    rw [hval]
    calc W M i domU U (N + 1) x ρ
        ≤ Qp M i (W M i domU U N) x ρ (f 0 (x, ρ)) + ((ε : ℝ) : EReal) := h0
      _ ≤ (eint (pred M ρ) g + (((N : ℝ) * ε : ℝ) : EReal)) + ((ε : ℝ) : EReal) :=
          add_le_add_left (hstep.trans hadd) _
      _ = eint (pred M ρ) g + ((((N + 1 : ℕ) : ℝ) * ε : ℝ) : EReal) := by
          rw [add_assoc, ← EReal.coe_add]; congr 2; push_cast; ring
theorem J_eq_W (hH : Hyp M i domU U) (n : ℕ) {x : ℝ} (hx : x ∈ domU)
    (ρ : ProbabilityMeasure EY) : J M i domU U n x ρ = W M i domU U n x ρ := by
  apply le_antisymm
  · unfold J
    refine iSup₂_le (fun f hf => ?_)
    obtain ⟨hms, hae⟩ := markov_admissible hH n f hf hx ρ
    have h := (verif hH n x ρ _ hms hae).2
    simp only [← markovWealth_eq_wealth] at h
    exact h
  · have hfin := (wgood hH n).fin x hx ρ
    have hδ : ∀ δ : ℝ, 0 < δ → W M i domU U n x ρ ≤ J M i domU U n x ρ + ((δ : ℝ) : EReal) := by
      intro δ hδ
      set ε : ℝ := δ / (n + 1) with hεdef
      have hε : 0 < ε := by positivity
      choose h hm hp using fun m => exists_eps_maximizer hH m hε
      set f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ := fun k => h (n - k - 1) with hfdef
      have hfg : ∀ k < n, Measurable (f k) ∧ ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
          f k (x, ρ) ∈ Dset M i domU x ∧
            W M i domU U (n - k) x ρ ≤
              Qp M i (W M i domU U (n - k - 1)) x ρ (f k (x, ρ)) + ((ε : ℝ) : EReal) := by
        intro k hk
        refine ⟨hm _, fun x hx ρ => ?_⟩
        have := hp (n - k - 1) x hx ρ
        have e : n - k - 1 + 1 = n - k := by omega
        rw [e] at this
        exact this
      have hfS : ∀ k < n, Measurable (f k) ∧
          ∀ x' ∈ domU, ∀ ρ' : ProbabilityMeasure EY, f k (x', ρ') ∈ Dset M i domU x' :=
        fun k hk => ⟨(hfg k hk).1, fun x hx ρ => ((hfg k hk).2 x hx ρ).1⟩
      have h1 := markov_ge hH n f hε.le hfg x hx ρ
      have h2 : eint (M.filteredLaw ρ n)
          (fun r => ((U (markovWealth M (fun _ => i) x ρ f n r) : ℝ) : EReal)) ≤
            J M i domU U n x ρ := by
        unfold J
        exact le_iSup₂_of_le (f := fun f (_ : f ∈ {f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ |
          ∀ k < n, Measurable (f k) ∧ ∀ x' ∈ domU, ∀ ρ' : ProbabilityMeasure EY,
            f k (x', ρ') ∈ Dset M i domU x'}) =>
          eint (M.filteredLaw ρ n)
            (fun r => ((U (markovWealth M (fun _ => i) x ρ f n r) : ℝ) : EReal))) f hfS le_rfl
      have h3 : (n : ℝ) * ε ≤ δ := by
        rw [hεdef, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      calc W M i domU U n x ρ ≤ _ := h1
        _ ≤ J M i domU U n x ρ + ((δ : ℝ) : EReal) :=
          add_le_add h2 (EReal.coe_le_coe_iff.2 h3)
    induction hJ : J M i domU U n x ρ using EReal.rec with
    | bot =>
      exfalso
      have := hδ 1 one_pos
      rw [hJ, EReal.bot_add] at this
      exact hfin.1 (le_bot_iff.1 this)
    | top => exact le_top
    | coe j =>
      obtain ⟨w, hw⟩ : ∃ w : ℝ, W M i domU U n x ρ = (w : EReal) :=
        ⟨(W M i domU U n x ρ).toReal, (EReal.coe_toReal hfin.2 hfin.1).symm⟩
      rw [hw, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add (fun δ hδpos => ?_)
      have := hδ δ hδpos
      rw [hJ, hw, ← EReal.coe_add, EReal.coe_le_coe_iff] at this
      exact this
theorem bellmanQ_J_eq (hH : Hyp M i domU U) (n : ℕ) {x : ℝ} (hx : x ∈ domU)
    (ρ : ProbabilityMeasure EY) {a : Fin d → ℝ} (ha : a ∈ Dset M i domU x) :
    bellmanQ M i (J M i domU U n) x ρ a = Qp M i (W M i domU U n) x ρ a := by
  have hW := wgood hH n
  have hint : ∀ y, eint (M.QR y) (fun z => J M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z)) =
      eint (M.QR y) (fun z => Wt M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z)) := by
    intro y
    apply eint_congr_ae
    filter_upwards [ha y] with z hz
    rw [J_eq_W hH n hz, Wt, Set.indicator_of_mem hz]
  have hmeas : Measurable (fun z => Wt M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z)) := by
    have h1 : Measurable (fun z : Fin d → ℝ => (1 + i) * (x + a ⬝ᵥ z)) :=
      measurable_const.mul (measurable_const.add
        (continuous_const.dotProduct continuous_id).measurable)
    have h2 : Measurable (fun z : Fin d → ℝ => M.Phi ρ z) :=
      (measurable_Phi M).comp (measurable_const.prodMk measurable_id)
    exact hW.meas.comp (h1.prodMk h2)
  unfold bellmanQ
  simp_rw [hint]
  rw [Qp_W_eq_Qp_Wt hH ρ ha]
  unfold Qp pred
  rw [eint_bind _ M.QR.measurable hmeas (E2_pos_fin hH n hx ρ ha)]
theorem twValue_eq (hH : Hyp M i domU U) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    twValue M i domU U N x = W M i domU U N x M.Q0 := by
  have hx' : x ∈ domU := by
    rcases hH.hdomU with h | h <;> rw [h]
    · exact Set.mem_Ici.2 hx.le
    · exact hx
  apply le_antisymm
  · unfold twValue
    refine iSup₂_le (fun φ hφ => ?_)
    obtain ⟨hm, hT⟩ := hφ
    rw [returnLaw_eq_filteredLaw] at hT ⊢
    exact (verif hH N x M.Q0 φ hm hT).2
  · rw [← J_eq_W hH N hx' M.Q0]
    unfold J
    refine iSup₂_le (fun f hf => ?_)
    obtain ⟨hms, hae⟩ := markov_admissible hH N f hf hx' M.Q0
    unfold twValue
    refine le_iSup₂_of_le (f := fun φ (_ : φ ∈ {φ | twAdmissible M i domU N x φ}) =>
      eint (M.returnLaw M.Q0 N) (fun r => ((U (wealth (fun _ => i) x φ N r) : ℝ) : EReal)))
      (markovStrategy M (fun _ => i) x M.Q0 f)
      ⟨hms, by rw [returnLaw_eq_filteredLaw]; exact hae⟩ ?_
    simp only [returnLaw_eq_filteredLaw, markovWealth_eq_wealth]
    exact le_rfl
theorem markov_opt (hH : Hyp M i domU U) (N : ℕ)
    (fstar : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → n ≤ N → IsMaximizer M i domU (J M i domU U (n - 1)) (fstar n))
    {x : ℝ} (hx : 0 < x) :
    twAdmissible M i domU N x (markovStrategy M (fun _ => i) x M.Q0 (fun n => fstar (N - n))) ∧
      eint (M.returnLaw M.Q0 N) (fun r => ((U (wealth (fun _ => i) x
          (markovStrategy M (fun _ => i) x M.Q0 (fun n => fstar (N - n))) N r) : ℝ) : EReal)) =
        twValue M i domU U N x := by
  have hx' : x ∈ domU := by
    rcases hH.hdomU with h | h <;> rw [h]
    · exact Set.mem_Ici.2 hx.le
    · exact hx
  set f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ := fun n => fstar (N - n) with hfdef
  have hfg : ∀ k < N, Measurable (f k) ∧ ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
      f k (x, ρ) ∈ Dset M i domU x ∧
        W M i domU U (N - k) x ρ ≤
          Qp M i (W M i domU U (N - k - 1)) x ρ (f k (x, ρ)) + ((0 : ℝ) : EReal) := by
    intro k hk
    obtain ⟨hmeas, hmax⟩ := hf (N - k) (by omega) (Nat.sub_le N k)
    refine ⟨hmeas, fun x hx ρ => ⟨(hmax x hx ρ).1, ?_⟩⟩
    obtain ⟨m, hm⟩ : ∃ m, N - k = m + 1 := ⟨N - k - 1, by omega⟩
    have hm' : N - k - 1 = m := by omega
    have hmx := hmax x hx ρ
    simp only [f]
    rw [hm'] at hmx ⊢
    rw [hm] at hmx ⊢
    rw [EReal.coe_zero, add_zero]
    show (⨆ a ∈ Dset M i domU x, Qp M i (W M i domU U m) x ρ a) ≤ _
    refine iSup₂_le (fun a ha => ?_)
    have h1 := hmx.2 a ha
    rwa [bellmanQ_J_eq hH m hx ρ ha, bellmanQ_J_eq hH m hx ρ hmx.1] at h1
  have hadm : ∀ k < N, Measurable (f k) ∧
      ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, f k (x, ρ) ∈ Dset M i domU x :=
    fun k hk => ⟨(hfg k hk).1, fun x hx ρ => ((hfg k hk).2 x hx ρ).1⟩
  obtain ⟨hms, hae⟩ := markov_admissible hH N f hadm hx' M.Q0
  have hadmT : twAdmissible M i domU N x (markovStrategy M (fun _ => i) x M.Q0 f) :=
    ⟨hms, by rw [returnLaw_eq_filteredLaw]; exact hae⟩
  refine ⟨hadmT, le_antisymm ?_ ?_⟩
  · unfold twValue
    exact le_iSup₂_of_le (f := fun φ (_ : φ ∈ {φ | twAdmissible M i domU N x φ}) =>
      eint (M.returnLaw M.Q0 N) (fun r => ((U (wealth (fun _ => i) x φ N r) : ℝ) : EReal)))
      (markovStrategy M (fun _ => i) x M.Q0 f) hadmT le_rfl
  · rw [twValue_eq hH N hx]
    have h := markov_ge hH N f le_rfl hfg x hx' M.Q0
    rw [mul_zero, EReal.coe_zero, add_zero] at h
    simp only [returnLaw_eq_filteredLaw]
    simp only [markovWealth_eq_wealth] at h
    exact h
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix NNReal
namespace BauerleRiederMDP.PartialObs.TW
open BauerleRiederMDP.RegimeSwitching (eint)
variable {EY : Type*} [MeasurableSpace EY] {d : ℕ} {M : Market EY d} {i : ℝ} {domU : Set ℝ}
  {U : ℝ → ℝ}
theorem F_sub_le {w ε : ℝ} {q : EReal} (h : (w : EReal) ≤ q + (ε : EReal)) :
    ((w - ε : ℝ) : EReal) ≤ q := by
  induction q using EReal.rec with
  | bot => simp at h
  | coe q =>
    have : w ≤ q + ε := by exact_mod_cast h
    exact_mod_cast (by linarith : w - ε ≤ q)
  | top => exact le_top
theorem F_fin_parts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {v : Ω → EReal}
    (h1 : eint μ v ≠ ⊥) (h2 : eint μ v ≠ ⊤) :
    ∫⁻ ω, (v ω).toENNReal ∂μ ≠ ⊤ ∧ ∫⁻ ω, (-v ω).toENNReal ∂μ ≠ ⊤ := by
  unfold eint at h1 h2
  generalize ∫⁻ ω, (v ω).toENNReal ∂μ = P at h1 h2 ⊢
  generalize ∫⁻ ω, (-v ω).toENNReal ∂μ = N at h1 h2 ⊢
  have hN : N ≠ ⊤ := by
    intro hN; rw [hN] at h1; simp at h1
  refine ⟨?_, hN⟩
  intro hP
  rw [hP] at h2
  lift N to ℝ≥0 using hN
  exact h2 (by simpa using EReal.top_sub_coe (N : ℝ))
theorem F_uniq (hH : Hyp M i domU U) {n : ℕ} (hn : WGood M i domU U n)
    (hn1 : WGood M i domU U (n + 1)) {x : ℝ} (hx : x ∈ domU) (ρ : ProbabilityMeasure EY)
    {a b : Fin d → ℝ} (ha : a ∈ Dbar M x) (hpa : prj M a = a)
    (hqa : Qb M i domU U n x ρ a = W M i domU U (n + 1) x ρ)
    (hb : b ∈ Dbar M x) (hpb : prj M b = b)
    (hqb : Qb M i domU U n x ρ b = W M i domU U (n + 1) x ρ) : a = b := by
  by_contra hab
  have hx0 : 0 ≤ x := domU_nonneg hH hx
  obtain ⟨hbot, htop⟩ := hn1.fin x hx ρ
  have hfa : Qb M i domU U n x ρ a ≠ ⊥ := by rw [hqa]; exact hbot
  have hfb : Qb M i domU U n x ρ b ≠ ⊥ := by rw [hqb]; exact hbot
  have hne : ¬ ∀ᵐ z ∂pred M ρ, x + a ⬝ᵥ z = x + b ⬝ᵥ z := by
    intro h
    apply not_ae_eq_of_prj_ne hH ρ (a := a) (b := b) (by rw [hpa, hpb]; exact hab)
    filter_upwards [h] with z hz using by linarith
  have hs := Qb_strict hH hn hx0 hx0 ha hb ρ (t := 1/2) (by norm_num) (by norm_num) hfa hfb hne
  have hc := Qb_concave hH hn hx0 hx0 ha hb ρ (t := 1/2) (by norm_num) (by norm_num) hfa hfb
  have hx2 : (1 - 1/2 : ℝ) * x + 1/2 * x = x := by ring
  rw [hx2] at hs hc
  have hm : (1 - 1/2 : ℝ) • a + (1/2 : ℝ) • b ∈ Dbar M x := by
    have := Dbar_comb ha hb (t := 1/2) (by norm_num) (by norm_num); rwa [hx2] at this
  have hle : Qb M i domU U n x ρ ((1 - 1/2 : ℝ) • a + (1/2 : ℝ) • b) ≤ W M i domU U (n + 1) x ρ := by
    rw [← Qb_sup hH hn hx ρ]
    exact le_iSup₂ (f := fun a (_ : a ∈ Dbar M x) => Qb M i domU U n x ρ a) _ hm
  have hle' := EReal.toReal_le_toReal hle hc.1 htop
  rw [hqa, hqb] at hs
  linarith
theorem F_conv (hH : Hyp M i domU U) {n : ℕ} (hn : WGood M i domU U n)
    (hn1 : WGood M i domU U (n + 1)) {x : ℝ} (hx : x ∈ domU) (ρ : ProbabilityMeasure EY)
    {g : ℕ → Fin d → ℝ} {C : ℝ} (hg : ∀ k, g k ∈ Dbar M x) (hpg : ∀ k, prj M (g k) = g k)
    (hgC : ∀ k, ‖g k‖ ≤ C) {w : ℝ} (hw : W M i domU U (n + 1) x ρ = (w : EReal))
    (hlow : ∀ k : ℕ, ((w - 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ Qb M i domU U n x ρ (g k))
    {a : Fin d → ℝ} (ha : a ∈ Dbar M x) (hpa : prj M a = a)
    (hqa : Qb M i domU U n x ρ a = W M i domU U (n + 1) x ρ) :
    Tendsto g atTop (𝓝 a) := by
  have hx0 : 0 ≤ x := domU_nonneg hH hx
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hmem : ∀ k, g (ns k) ∈ Metric.closedBall (0 : Fin d → ℝ) C := fun k => by
    simpa using hgC (ns k)
  obtain ⟨b, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Fin d → ℝ) C).tendsto_subseq hmem
  refine ⟨φ, ?_⟩
  have hlim' : Tendsto (fun k => g (ns (φ k))) atTop (𝓝 b) := hlim
  have hb : b ∈ Dbar M x :=
    (isClosed_Dbar M x).mem_of_tendsto hlim' (Eventually.of_forall fun k => hg _)
  have hcont : Continuous (prj M) := LinearMap.continuous_of_finiteDimensional _
  have hpb : prj M b = b := by
    have h1 : Tendsto (fun k => prj M (g (ns (φ k)))) atTop (𝓝 (prj M b)) :=
      (hcont.tendsto b).comp hlim'
    simp only [hpg] at h1
    exact tendsto_nhds_unique h1 hlim'
  have hnsφ : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hle1 : Qb M i domU U n x ρ b ≤ W M i domU U (n + 1) x ρ := by
    rw [← Qb_sup hH hn hx ρ]
    exact le_iSup₂ (f := fun a (_ : a ∈ Dbar M x) => Qb M i domU U n x ρ a) _ hb
  have husc := Qb_usc hH hn hx0 ρ (fun k => hg (ns (φ k))) hlim'
  have hε : Tendsto (fun k => (((w - 1 / ((ns (φ k) : ℝ) + 1) : ℝ)) : EReal)) atTop (𝓝 (w : EReal)) := by
    apply EReal.tendsto_coe.2
    have : Tendsto (fun k => 1 / ((ns (φ k) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hnsφ
    simpa using (tendsto_const_nhds (x := w)).sub this
  have hle2 : (w : EReal) ≤ limsup (fun k => Qb M i domU U n x ρ (g (ns (φ k)))) atTop := by
    rw [← hε.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun k => hlow _)
  have hqb : Qb M i domU U n x ρ b = W M i domU U (n + 1) x ρ :=
    le_antisymm hle1 (hw ▸ hle2.trans husc)
  have := F_uniq hH hn hn1 hx ρ hb hpb hqb ha hpa hqa
  rw [← this]; exact hlim'
theorem F_ofReal_toReal_le (e : EReal) : ENNReal.ofReal e.toReal ≤ e.toENNReal := by
  induction e using EReal.rec with
  | bot => simp
  | coe r => simp
  | top => exact le_top
theorem F_mem_Dset_deriv (hH : Hyp M i domU U) (hIoi : domU = Set.Ioi 0)
    (hderiv : ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 < s → s < t → t < δ →
      K * (t - s) ≤ U t - U s)
    {n : ℕ} (hn : WGood M i domU U n) (hn1 : WGood M i domU U (n + 1)) {x : ℝ}
    (hx : x ∈ domU) (ρ : ProbabilityMeasure EY) {a : Fin d → ℝ} (ha : a ∈ Dbar M x)
    (hqa : Qb M i domU U n x ρ a = W M i domU U (n + 1) x ρ) : a ∈ Dset M i domU x := by
  by_contra hnot
  have hx0 : 0 < x := by rw [hIoi] at hx; exact hx
  have hi1 : 0 < 1 + i := by linarith [hH.hi]
  have hmemI : ∀ w : ℝ, 0 < w → w ∈ domU := fun w hw => by rw [hIoi]; exact hw
  set μ := pred M ρ with hμ
  have hum : Measurable (fun z : Fin d → ℝ => x + a ⬝ᵥ z) :=
    (continuous_const.add (Continuous.dotProduct continuous_const continuous_id)).measurable
  set A : Set (Fin d → ℝ) := {z | x + a ⬝ᵥ z ≤ 0} with hA
  have hAm : MeasurableSet A := measurableSet_le hum measurable_const
  have hu : ∀ᵐ z ∂μ, 0 ≤ x + a ⬝ᵥ z := ae_pred_of_mem_Dbar ρ ha
  have hμA : μ A ≠ 0 := by
    intro h0
    apply hnot
    have hae : ∀ᵐ z ∂μ, z ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
    refine (mem_domU_of_ae_pred hH ρ x a ?_).2
    filter_upwards [hae] with z hz
    simp only [hA, Set.mem_ofPred_eq, not_le] at hz
    exact hmemI _ (mul_pos hi1 hz)
  have hPhim : Measurable (fun z : Fin d → ℝ => M.Phi ρ z) :=
    (measurable_Phi M).comp (measurable_const.prodMk measurable_id)
  have hWbm := measurable_Wb hH hn
  set F : (Fin d → ℝ) → EReal := fun z => Wb M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z)
    with hFdef
  have hFm : Measurable F :=
    hWbm.comp ((measurable_const.mul hum).prodMk hPhim)
  obtain ⟨hWbot, hWtop⟩ := hn1.fin x hx ρ
  have hQa : eint μ F = W M i domU U (n + 1) x ρ := hqa
  obtain ⟨hP, hN⟩ := F_fin_parts (μ := μ) (v := F) (by rw [hQa]; exact hWbot)
    (by rw [hQa]; exact hWtop)
  have hFtop : ∀ᵐ z ∂μ, F z ≠ ⊤ := by
    filter_upwards [ae_lt_top' hFm.ereal_toENNReal.aemeasurable hP] with z hz h
    simp [h] at hz
  have hFbot : ∀ᵐ z ∂μ, F z ≠ ⊥ := by
    filter_upwards [ae_lt_top' hFm.neg.ereal_toENNReal.aemeasurable hN] with z hz h
    simp [h] at hz
  have hFA : ∀ᵐ z ∂μ, z ∈ A → F z = c0 domU U := by
    filter_upwards [hu] with z hz hzA
    have h0 : x + a ⬝ᵥ z = 0 := le_antisymm hzA hz
    simp [hFdef, Wb, h0]
  have hc0bot : c0 domU U ≠ ⊥ := by
    intro h
    apply hμA
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hFA, hFbot] with z h1 h2 hzA
    exact h2 (by rw [h1 hzA, h])
  set c : ℝ := (c0 domU U).toReal with hcdef
  have hc : c0 domU U = (c : EReal) := (EReal.coe_toReal (c0_ne_top hH) hc0bot).symm
  set Fr : (Fin d → ℝ) → ℝ := fun z => (F z).toReal with hFrdef
  have hFrm : Measurable Fr := hFm.ereal_toReal
  have hFeq : ∀ᵐ z ∂μ, F z = ((Fr z : ℝ) : EReal) := by
    filter_upwards [hFtop, hFbot] with z h1 h2 using (EReal.coe_toReal h1 h2).symm
  set w : ℝ := (W M i domU U (n + 1) x ρ).toReal with hwdef
  have hw : W M i domU U (n + 1) x ρ = (w : EReal) := (EReal.coe_toReal hWtop hWbot).symm
  have hFrpos : ∫⁻ z, ENNReal.ofReal (Fr z) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hP (lintegral_mono fun z => F_ofReal_toReal_le (F z))
  have heF := eint_coe_eq μ hFrm.aestronglyMeasurable hFrpos
  rw [← eint_congr_ae hFeq, hQa, hw] at heF
  have hFrint : Integrable Fr μ := by
    by_contra hni
    rw [if_neg hni] at heF
    exact EReal.coe_ne_bot _ heF
  rw [if_pos hFrint] at heF
  have hwint : w = ∫ z, Fr z ∂μ := by exact_mod_cast heF
  set Vr : (Fin d → ℝ) → ℝ := fun z => (Wb M i domU U n ((1 + i) * x) (M.Phi ρ z)).toReal
    with hVrdef
  have hVrm : Measurable Vr :=
    (hWbm.comp (measurable_const.prodMk hPhim)).ereal_toReal
  have hx1 : (1 + i) * x ∈ domU := hmemI _ (mul_pos hi1 hx0)
  obtain ⟨Au, Bu, hBu, hup⟩ := hn.upper
  have hVb : ∀ z, Vr z = (W M i domU U n ((1 + i) * x) (M.Phi ρ z)).toReal := fun z => by
    simp [hVrdef, Wb, mul_pos hi1 hx0]
  have hVint : Integrable Vr μ := by
    refine Integrable.of_bound hVrm.aestronglyMeasurable
      (max |U ((1 + i) ^ n * ((1 + i) * x))| |Au + Bu * ((1 + i) * x)|)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, hVb]
    obtain ⟨hb1, hb2⟩ := hn.fin _ hx1 (M.Phi ρ z)
    apply abs_le_max_abs_abs
    · exact EReal.toReal_le_toReal (hn.lower _ hx1 _) (EReal.coe_ne_bot _) hb2 |>.trans_eq'
        (EReal.toReal_coe _).symm
    · exact (EReal.toReal_le_toReal (hup _ hx1 _) hb1 (EReal.coe_ne_top _)).trans_eq
        (EReal.toReal_coe _)
  set D : ℝ := ∫ z, Aᶜ.indicator (fun z => Vr z - Fr z) z ∂μ with hDdef
  have hμAr : 0 < μ.real A := ENNReal.toReal_pos hμA (measure_ne_top μ A)
  set K' : ℝ := (|D| + 1) / μ.real A with hK'
  set H : (Fin d → ℝ) → ℝ := fun z =>
    A.indicator (fun _ => K') z + Aᶜ.indicator (fun z => Vr z - Fr z) z with hHdef
  have hHint : Integrable H μ :=
    ((integrable_const K').indicator hAm).add ((hVint.sub hFrint).indicator hAm.compl)
  have hHval : ∫ z, H z ∂μ = μ.real A * K' + D := by
    have h1 : Integrable (fun z => A.indicator (fun _ => K') z) μ :=
      (integrable_const K').indicator hAm
    have h2 : Integrable (fun z => Aᶜ.indicator (fun z => Vr z - Fr z) z) μ :=
      (hVint.sub hFrint).indicator hAm.compl
    rw [hHdef, integral_add h1 h2, integral_indicator_const K' hAm, smul_eq_mul]
  have hHpos : 0 < ∫ z, H z ∂μ := by
    rw [hHval]
    have : μ.real A * K' = |D| + 1 := by rw [hK']; field_simp
    rw [this]; linarith [neg_abs_le D]
  set β : ℝ := (1 + i) ^ n * (1 + i) * x with hβ
  have hβpos : 0 < β := by positivity
  obtain ⟨δ, hδ, hK⟩ := hderiv (2 * K' / β)
  set t : ℝ := min (1 / 2) (δ / (2 * β)) with htdef
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have htδ : β * t < δ := by
    have : t ≤ δ / (2 * β) := min_le_right _ _
    calc β * t ≤ β * (δ / (2 * β)) := mul_le_mul_of_nonneg_left this hβpos.le
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  set Gt : (Fin d → ℝ) → ℝ := fun z => Fr z + t * H z with hGdef
  have hGint : Integrable Gt μ := hFrint.add (hHint.const_mul t)
  set Ft : (Fin d → ℝ) → EReal :=
    fun z => Wb M i domU U n ((1 + i) * (x + ((1 - t) • a) ⬝ᵥ z)) (M.Phi ρ z) with hFtdef
  have hG : ∀ᵐ z ∂μ, ((Gt z : ℝ) : EReal) ≤ Ft z := by
    filter_upwards [hu, hFeq] with z hz hFz
    have harg : x + ((1 - t) • a) ⬝ᵥ z = (1 - t) * (x + a ⬝ᵥ z) + t * x := by
      rw [smul_dotProduct, smul_eq_mul]; ring
    by_cases hzA : z ∈ A
    · have h0 : x + a ⬝ᵥ z = 0 := le_antisymm hzA hz
      have hFrz : Fr z = c := by simp [hFrdef, hFdef, Wb, h0, hcdef]
      have hHz : H z = K' := by
        simp [hHdef, hzA]
      have htx : 0 < (1 + i) * (t * x) := by positivity
      have hFtz : Ft z = W M i domU U n ((1 + i) * (t * x)) (M.Phi ρ z) := by
        simp only [hFtdef, harg, h0, mul_zero, zero_add, Wb, if_pos htx]
      rw [hFtz]
      refine le_trans ?_ (hn.lower _ (hmemI _ htx) _)
      set τ := (1 + i) ^ n * ((1 + i) * (t * x)) with hτ
      have hτβ : τ = β * t := by rw [hτ, hβ]; ring
      have hτpos : 0 < τ := by rw [hτβ]; positivity
      have hk := hK (τ / 2) τ (by positivity) (by linarith) (by rw [hτβ]; exact htδ)
      have hcU : c ≤ U (τ / 2) := by
        have := c0_le hH (hmemI (τ / 2) (by positivity))
        rw [hc] at this; exact_mod_cast this
      have hKt : 2 * K' / β * (τ - τ / 2) = t * K' := by rw [hτβ]; field_simp; ring
      rw [hKt] at hk
      have : Gt z = c + t * K' := by simp only [hGdef, hFrz, hHz]
      rw [this]; exact_mod_cast (by linarith : c + t * K' ≤ U τ)
    · have hpos : 0 < x + a ⬝ᵥ z := by
        simp only [hA, Set.mem_ofPred_eq, not_le] at hzA; exact hzA
      have hHz : H z = Vr z - Fr z := by
        simp [hHdef, hzA]
      have hw1 : 0 < (1 + i) * (x + a ⬝ᵥ z) := mul_pos hi1 hpos
      have hFz' : F z = W M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z) := by
        simp only [hFdef, Wb, if_pos hw1]
      have harg2 : (1 + i) * (x + ((1 - t) • a) ⬝ᵥ z) =
          (1 - t) * ((1 + i) * (x + a ⬝ᵥ z)) + t * ((1 + i) * x) := by rw [harg]; ring
      have hw2 : 0 < (1 + i) * (x + ((1 - t) • a) ⬝ᵥ z) := by
        rw [harg2]
        have : 0 < 1 - t := by linarith
        positivity
      have hFtz : Ft z = W M i domU U n ((1 - t) * ((1 + i) * (x + a ⬝ᵥ z)) + t * ((1 + i) * x))
          (M.Phi ρ z) := by
        simp only [hFtdef, Wb, if_pos hw2, harg2]
      have hconc := (hn.conc (M.Phi ρ z)).concaveOn.2 (hmemI _ hw1) hx1
        (show (0 : ℝ) ≤ 1 - t by linarith) ht0.le (by ring)
      simp only [smul_eq_mul] at hconc
      have hGz : Gt z = (1 - t) * (W M i domU U n ((1 + i) * (x + a ⬝ᵥ z)) (M.Phi ρ z)).toReal +
          t * (W M i domU U n ((1 + i) * x) (M.Phi ρ z)).toReal := by
        simp only [hGdef, hHz, hVb, hFrdef, hFz']; ring
      rw [hGz, hFtz]
      have hw3 : 0 < (1 - t) * ((1 + i) * (x + a ⬝ᵥ z)) + t * ((1 + i) * x) := harg2 ▸ hw2
      obtain ⟨hb1, hb2⟩ := hn.fin _ (hmemI _ hw3) (M.Phi ρ z)
      rw [← EReal.coe_toReal hb2 hb1]
      exact_mod_cast hconc
  have hGpos : ∫⁻ z, ENNReal.ofReal (Gt z) ∂μ ≠ ⊤ := (hGint.lintegral_lt_top).ne
  have heG := eint_coe_eq μ hGint.aestronglyMeasurable hGpos
  rw [if_pos hGint] at heG
  have hdst : (1 - t) • a ∈ Dset M i domU x :=
    smul_mem_Dset_of_Dbar hH hx0 ha (by linarith) (by linarith)
  have hle : Qb M i domU U n x ρ ((1 - t) • a) ≤ W M i domU U (n + 1) x ρ := by
    rw [← Qb_sup hH hn hx ρ]
    exact le_iSup₂ (f := fun a (_ : a ∈ Dbar M x) => Qb M i domU U n x ρ a) _
      (Dset_subset_Dbar hH x hdst)
  have hchain : ((∫ z, Gt z ∂μ : ℝ) : EReal) ≤ (w : EReal) := by
    rw [← heG, ← hw]
    exact (eint_mono_ae hG).trans hle
  have hchain' : ∫ z, Gt z ∂μ ≤ w := by exact_mod_cast hchain
  rw [hGdef, integral_add hFrint (hHint.const_mul t), integral_const_mul, ← hwint] at hchain'
  have : 0 < t * ∫ z, H z ∂μ := mul_pos ht0 hHpos
  linarith
theorem exists_maximizer (hH : Hyp M i domU U)
    (hcond : domU = Set.Ici 0 ∨ (∀ x ∈ domU, IsClosed (Dset M i domU x)) ∨
      ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 < s → s < t → t < δ → K * (t - s) ≤ U t - U s)
    (n : ℕ) :
    ∃ f : ℝ × ProbabilityMeasure EY → Fin d → ℝ, Measurable f ∧
      ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, f (x, ρ) ∈ Dset M i domU x ∧
        ∀ a ∈ Dset M i domU x,
          Qp M i (W M i domU U n) x ρ a ≤ Qp M i (W M i domU U n) x ρ (f (x, ρ)) := by
  classical
  have hn := wgood hH n
  have hn1 := wgood hH (n + 1)
  have hdomm := measurableSet_domU hH
  have hex := fun k : ℕ => exists_eps_maximizer hH n (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  choose h hhm hh using hex
  obtain ⟨C, hC0, hC⟩ := exists_prj_bound hH
  have hcont : Continuous (prj M) := LinearMap.continuous_of_finiteDimensional _
  let F : ℝ × ProbabilityMeasure EY → Fin d → ℝ := fun p =>
    if hp : p.1 ∈ domU then Classical.choose (exists_max_Qb hH hn hp p.2) else 0
  have hFspec : ∀ x (hx : x ∈ domU) (ρ : ProbabilityMeasure EY), F (x, ρ) ∈ Dbar M x ∧
      prj M (F (x, ρ)) = F (x, ρ) ∧ Qb M i domU U n x ρ (F (x, ρ)) = W M i domU U (n + 1) x ρ := by
    intro x hx ρ
    have := Classical.choose_spec (exists_max_Qb hH hn hx ρ)
    simp only [F, dif_pos hx]
    exact this
  let G : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ := fun k p =>
    if p.1 ∈ domU then prj M (h k p) else 0
  have hGm : ∀ k, Measurable (G k) := fun k =>
    Measurable.ite (hdomm.preimage measurable_fst) (hcont.measurable.comp (hhm k)) measurable_const
  have hGlim : ∀ p, Tendsto (fun k => G k p) atTop (𝓝 (F p)) := by
    rintro ⟨x, ρ⟩
    by_cases hx : x ∈ domU
    · have hG' : (fun k => G k (x, ρ)) = fun k => prj M (h k (x, ρ)) := by
        funext k; simp only [G, if_pos hx]
      rw [hG']
      obtain ⟨hFa, hFp, hFq⟩ := hFspec x hx ρ
      obtain ⟨hWbot, hWtop⟩ := hn1.fin x hx ρ
      refine F_conv hH hn hn1 hx ρ (g := fun k => prj M (h k (x, ρ))) (C := C * x)
        (w := (W M i domU U (n + 1) x ρ).toReal) ?_ ?_ ?_ (EReal.coe_toReal hWtop hWbot).symm ?_
        hFa hFp hFq
      · intro k; exact (prj_mem_Dbar_iff M _).2 (Dset_subset_Dbar hH x (hh k x hx ρ).1)
      · intro k; exact prj_prj M _
      · intro k; exact hC x (domU_nonneg hH hx) _ (Dset_subset_Dbar hH x (hh k x hx ρ).1)
      · intro k
        apply F_sub_le
        rw [EReal.coe_toReal hWtop hWbot, Qb_prj, Qb_eq_Qp hH hn ρ (hh k x hx ρ).1]
        exact (hh k x hx ρ).2
    · have hG' : (fun k => G k (x, ρ)) = fun _ => 0 := by
        funext k; simp only [G, if_neg hx]
      have hF' : F (x, ρ) = 0 := by simp only [F, dif_neg hx]
      rw [hG', hF']
      exact tendsto_const_nhds
  have hFm : Measurable F := measurable_of_tendsto_metrizable hGm (tendsto_pi_nhds.2 hGlim)
  refine ⟨F, hFm, fun x hx ρ => ?_⟩
  obtain ⟨hFa, hFp, hFq⟩ := hFspec x hx ρ
  have hmem : F (x, ρ) ∈ Dset M i domU x := by
    rcases hH.hdomU with hIci | hIoi
    · rw [Dset_eq_Dbar_of_Ici hH hIci]; exact hFa
    · rcases hcond with hc | hc | hc
      · rw [Dset_eq_Dbar_of_Ici hH hc]; exact hFa
      · have hx0 : 0 < x := by rw [hIoi] at hx; exact hx
        have ht : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
        have ht2 := ht.smul_const (F (x, ρ))
        rw [one_smul] at ht2
        refine (hc x hx).mem_of_tendsto ht2 (Eventually.of_forall fun k => ?_)
        have h1 : 0 < 1 / ((k : ℝ) + 1) := by positivity
        have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        exact smul_mem_Dset_of_Dbar hH hx0 hFa (by linarith) (by linarith)
      · exact F_mem_Dset_deriv hH hIoi hc hn hn1 hx ρ hFa hFq
  refine ⟨hmem, fun a ha => ?_⟩
  rw [← Qb_eq_Qp hH hn ρ ha, ← Qb_eq_Qp hH hn ρ hmem, hFq, ← Qb_sup hH hn hx ρ]
  exact le_iSup₂ (f := fun a (_ : a ∈ Dbar M x) => Qb M i domU U n x ρ a) a
    (Dset_subset_Dbar hH x ha)
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix
namespace BauerleRiederMDP.PartialObs.TW
theorem main {EY : Type*} [MeasurableSpace EY] [StandardBorelSpace EY] {d : ℕ}
    (M : Market EY d) (i : ℝ) (hi : 0 ≤ i) (domU : Set ℝ)
    (hdomU : domU = Set.Ici 0 ∨ domU = Set.Ioi 0) (U : ℝ → ℝ) (hU : IsUtility domU U)
    (hFM : FM61 M)
    (hD : ∀ (x : ℝ) (y y' : EY),
      {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y, (1 + i) * (x + a ⬝ᵥ z) ∈ domU} =
        {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y', (1 + i) * (x + a ⬝ᵥ z) ∈ domU}) :
    (∀ (n : ℕ) (ρ : ProbabilityMeasure EY),
      (∀ x ∈ domU, J M i domU U n x ρ ≠ ⊥ ∧ J M i domU U n x ρ ≠ ⊤) ∧
        StrictMonoOn (fun x => J M i domU U n x ρ) domU ∧
        StrictConcaveOn ℝ domU (fun x => (J M i domU U n x ρ).toReal) ∧
        ContinuousOn (fun x => J M i domU U n x ρ) domU) ∧
    (∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, J M i domU U 0 x ρ = ((U x : ℝ) : EReal)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
      J M i domU U n x ρ = ⨆ a ∈ Dset M i domU x, bellmanQ M i (J M i domU U (n - 1)) x ρ a) ∧
    (∀ (N : ℕ) (x : ℝ), 0 < x → twValue M i domU U N x = J M i domU U N x M.Q0) ∧
    ((domU = Set.Ici 0 ∨ (∀ x ∈ domU, IsClosed (Dset M i domU x)) ∨
        ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 < s → s < t → t < δ → K * (t - s) ≤ U t - U s) →
      ∀ n : ℕ, 1 ≤ n → ∃ f : ℝ × ProbabilityMeasure EY → Fin d → ℝ,
        IsMaximizer M i domU (J M i domU U (n - 1)) f) ∧
    (∀ (N : ℕ) (fstar : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ),
      (∀ n : ℕ, 1 ≤ n → n ≤ N → IsMaximizer M i domU (J M i domU U (n - 1)) (fstar n)) →
      ∀ x : ℝ, 0 < x →
        twAdmissible M i domU N x
            (markovStrategy M (fun _ => i) x M.Q0 (fun n => fstar (N - n))) ∧
          BauerleRiederMDP.RegimeSwitching.eint (M.returnLaw M.Q0 N) (fun r => ((U (wealth (fun _ => i) x
              (markovStrategy M (fun _ => i) x M.Q0 (fun n => fstar (N - n))) N r) : ℝ) :
                EReal)) = twValue M i domU U N x) := by
  have hH : Hyp M i domU U := ⟨hi, hdomU, hU, hFM, hD⟩
  have hJW : ∀ n x, x ∈ domU → ∀ ρ, J M i domU U n x ρ = W M i domU U n x ρ :=
    fun n x hx ρ => J_eq_W hH n hx ρ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n ρ
    have hg := wgood hH n
    refine ⟨fun x hx => by rw [hJW n x hx]; exact hg.fin x hx ρ, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only
      rw [hJW n x hx, hJW n y hy]
      exact hg.mono ρ hx hy hxy
    · refine (hg.conc ρ).congr ?_
      intro x hx
      simp only
      rw [hJW n x hx]
    · refine (hg.cont ρ).congr ?_
      intro x hx
      simp only
      rw [hJW n x hx]
  · intro x hx ρ
    rw [hJW 0 x hx]
    rfl
  · intro n hn x hx ρ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hJW _ x hx]
    simp only [Nat.add_sub_cancel]
    show (⨆ a ∈ Dset M i domU x, Qp M i (W M i domU U m) x ρ a) = _
    refine iSup_congr (fun a => iSup_congr (fun ha => ?_))
    rw [bellmanQ_J_eq hH m hx ρ ha]
  · intro N x hx
    rw [twValue_eq hH N hx, hJW N x (by
      rcases hdomU with h | h <;> rw [h] <;> simp [hx.le, hx])]
  · intro hcond n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨f, hfm, hf⟩ := exists_maximizer hH hcond m
    refine ⟨f, hfm, fun x hx ρ => ⟨(hf x hx ρ).1, fun a ha => ?_⟩⟩
    simp only [Nat.add_sub_cancel]
    rw [bellmanQ_J_eq hH m hx ρ ha, bellmanQ_J_eq hH m hx ρ (hf x hx ρ).1]
    exact (hf x hx ρ).2 a ha
  · intro N fstar hf x hx
    exact markov_opt hH N fstar hf hx
end BauerleRiederMDP.PartialObs.TW

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix
open BauerleRiederMDP.PartialObs

theorem solution {EY : Type*} [MeasurableSpace EY] [StandardBorelSpace EY] {d : ℕ}
    (M : Market EY d) (i : ℝ) (hi : 0 ≤ i) (domU : Set ℝ)
    (hdomU : domU = Set.Ici 0 ∨ domU = Set.Ioi 0) (U : ℝ → ℝ) (hU : IsUtility domU U)
    (hFM : FM61 M)
    (hD : ∀ (x : ℝ) (y y' : EY),
      {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y, (1 + i) * (x + a ⬝ᵥ z) ∈ domU} =
        {a : Fin d → ℝ | ∀ᵐ z ∂M.QR y', (1 + i) * (x + a ⬝ᵥ z) ∈ domU}) :
    (∀ (n : ℕ) (ρ : ProbabilityMeasure EY),
      (∀ x ∈ domU, J M i domU U n x ρ ≠ ⊥ ∧ J M i domU U n x ρ ≠ ⊤) ∧
        StrictMonoOn (fun x => J M i domU U n x ρ) domU ∧
        StrictConcaveOn ℝ domU (fun x => (J M i domU U n x ρ).toReal) ∧
        ContinuousOn (fun x => J M i domU U n x ρ) domU) ∧
    (∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY, J M i domU U 0 x ρ = ((U x : ℝ) : EReal)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x ∈ domU, ∀ ρ : ProbabilityMeasure EY,
      J M i domU U n x ρ = ⨆ a ∈ Dset M i domU x, bellmanQ M i (J M i domU U (n - 1)) x ρ a) ∧
    (∀ (N : ℕ) (x : ℝ), 0 < x → twValue M i domU U N x = J M i domU U N x M.Q0) ∧
    ((domU = Set.Ici 0 ∨ (∀ x ∈ domU, IsClosed (Dset M i domU x)) ∨
        ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 < s → s < t → t < δ → K * (t - s) ≤ U t - U s) →
      ∀ n : ℕ, 1 ≤ n → ∃ f : ℝ × ProbabilityMeasure EY → Fin d → ℝ,
        IsMaximizer M i domU (J M i domU U (n - 1)) f) ∧
    (∀ (N : ℕ) (fstar : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ),
      (∀ n : ℕ, 1 ≤ n → n ≤ N → IsMaximizer M i domU (J M i domU U (n - 1)) (fstar n)) →
      ∀ x : ℝ, 0 < x →
        twAdmissible M i domU N x
            (markovStrategy M (fun _ => i) x M.Q0 (fun n => fstar (N - n))) ∧
          BauerleRiederMDP.RegimeSwitching.eint (M.returnLaw M.Q0 N) (fun r => ((U (wealth (fun _ => i) x
              (markovStrategy M (fun _ => i) x M.Q0 (fun n => fstar (N - n))) N r) : ℝ) :
                EReal)) = twValue M i domU U N x) :=
  BauerleRiederMDP.PartialObs.TW.main M i hi domU hdomU U hU hFM hD
