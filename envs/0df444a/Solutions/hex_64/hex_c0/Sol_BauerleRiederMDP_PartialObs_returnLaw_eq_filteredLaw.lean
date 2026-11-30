-- Prove2me | solution 1 for BauerleRiederMDP.PartialObs.returnLaw_eq_filteredLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:14:25.610713+00:00
-- url     : https://prove2.me/submissions/f674e06c-a3e3-46f0-9cd9-fc58d9bb8f83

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

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix
open BauerleRiederMDP.PartialObs

theorem solution {EY : Type*} [MeasurableSpace EY] {d : ℕ} (M : Market EY d)
    (ρ : ProbabilityMeasure EY) (n : ℕ) : M.returnLaw ρ n = M.filteredLaw ρ n :=
  BauerleRiederMDP.PartialObs.TW.returnLaw_eq_filteredLaw M ρ n
