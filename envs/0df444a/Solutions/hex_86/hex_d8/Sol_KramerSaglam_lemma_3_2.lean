-- Prove2me | solution 1 for KramerSaglam.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T02:27:39.435807+00:00
-- url     : https://prove2.me/submissions/cfb37b6d-7949-4fe9-8a55-60167dc33a8f

import Mathlib
import Definitions.hex_46.hex_97.Def_KramerSaglam_Scalars
import Definitions.hex_c4.hex_99.Def_KramerSaglam_Conditional
import Definitions.hex_cd.hex_61.Def_KramerSaglam_Model
import Definitions.hex_23.hex_c3.Def_KramerSaglam_PairSetup

open MeasureTheory
open KramerSaglam Set
noncomputable section
namespace TwoBits82
variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable {B C : Set Ω}

lemma halves (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hb : P.real B = 1/2) :
    tsInfo P C (sigma B) ⊥ =
      4 * (P.real (B ∩ C) - P.real (Bᶜ ∩ C))^2 := by
  classical
  let a := 2 * P.real (B ∩ C)
  let b := 2 * P.real (Bᶜ ∩ C)
  let f := C.indicator (fun _ => (1:ℝ))
  let z := B.piecewise (fun _ => a) (fun _ => b)
  have hbc : P.real Bᶜ = 1/2 := by rw [probReal_compl_eq_one_sub hB,hb]; norm_num
  have hf : Integrable f P := (integrable_const _).indicator hC
  have hz : Integrable z P := Integrable.piecewise hB (integrable_const _).integrableOn
    (integrable_const _).integrableOn
  have h₁ : ∫ x in B, z x ∂P = ∫ x in B, f x ∂P := by
    rw [setIntegral_congr_fun hB (g := fun _ => a) (fun x hx => by simp [z,hx])]
    unfold f
    rw [setIntegral_indicator hC,setIntegral_const,setIntegral_const,hb]
    simp only [smul_eq_mul,a]
    ring
  have h₂ : ∫ x in Bᶜ, z x ∂P = ∫ x in Bᶜ, f x ∂P := by
    rw [setIntegral_congr_fun hB.compl (g := fun _ => b) (fun x hx => by
      simp [z,show x ∉ B from hx])]
    unfold f
    rw [setIntegral_indicator hC,setIntegral_const,setIntegral_const,hbc]
    simp only [smul_eq_mul,b]
    ring
  have hσ : sigma B ≤ m := MeasurableSpace.generateFrom_singleton_le hB
  have hs : MeasurableSet[sigma B] B := MeasurableSpace.measurableSet_generateFrom (by simp)
  have hc : z =ᵐ[P] condMean P C (sigma B) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hσ hf (fun s _ _ => hz.integrableOn) ?_
      ((StronglyMeasurable.piecewise hs stronglyMeasurable_const
        stronglyMeasurable_const).aestronglyMeasurable)
    intro s h _
    rcases measurableSet_generateFrom_singleton_iff.mp h with rfl|rfl|rfl|rfl
    · simp
    · exact h₁
    · exact h₂
    · rw [setIntegral_univ,setIntegral_univ,← integral_add_compl hB hz,
        ← integral_add_compl hB hf,h₁,h₂]
  have hts : tsGiven P C (sigma B) = 1/2 * tsallis a + 1/2 * tsallis b := by
    unfold tsGiven
    trans ∫ x, B.piecewise (fun _ => tsallis a) (fun _ => tsallis b) x ∂P
    · apply integral_congr_ae
      filter_upwards [hc] with x hx
      rw [← hx]
      by_cases hx' : x ∈ B <;> simp [z,Set.piecewise,hx']
    rw [integral_piecewise hB (integrable_const _).integrableOn (integrable_const _).integrableOn,
      setIntegral_const,setIntegral_const,hb,hbc,smul_eq_mul,smul_eq_mul]
  have hbot : tsGiven P C ⊥ = tsallis (P.real C) := by
    simp [tsGiven,condMean,condExp_bot,integral_indicator hC]
  have part : P.real C = P.real (B ∩ C) + P.real (Bᶜ ∩ C) := by
    rw [inter_comm B C,inter_comm Bᶜ C,← sdiff_eq]
    exact (measureReal_inter_add_sdiff hB).symm
  rw [tsInfo,sup_bot_eq,hts,hbot,part]
  unfold tsallis a b
  ring

variable {n : ℕ} {p : ℝ} {g : GeneralCK.Cube n → ℝ} {X Y : Ω → GeneralCK.Cube n}
def flip (i : Fin n) (x : GeneralCK.Cube n) : GeneralCK.Cube n :=
  fun j => if j = i then !(x j) else x j

lemma invol (i : Fin n) (x : GeneralCK.Cube n) : flip i (flip i x) = x := by
  ext j
  by_cases hj : j = i <;> simp [flip,hj]

lemma preserved (h : IsModel P p g X Y C) (i : Fin n) (S : Set (GeneralCK.Cube n)) :
    P.real (Y ⁻¹' S) = P.real ((flip i ∘ Y) ⁻¹' S) := by
  let F := fun w => (X w,Y w)
  let G := fun w => (flip i (X w),flip i (Y w))
  have mf : Measurable F := h.measurable_X.prodMk h.measurable_Y
  have mi : Measurable (flip i) := measurable_of_countable _
  have mg : Measurable G := (mi.comp h.measurable_X).prodMk (mi.comp h.measurable_Y)
  have atom (x y : GeneralCK.Cube n) : P.real (F ⁻¹' {(x,y)}) =
      (2 : ℝ) ^ (-(n : ℤ)) * GeneralCK.noiseKernel p x y := by
    have e : F ⁻¹' {(x,y)} = X ⁻¹' {x} ∩ Y ⁻¹' {y} := by ext; simp [F]
    rw [e,← measureReal_inter_add_sdiff (μ := P) h.measurableSet_C,sdiff_eq,
      h.mass_C,h.mass_compl]
    ring
  have eq : P.map F = P.map G := by
    apply Measure.ext_of_singleton
    rintro ⟨x,y⟩
    have e : G ⁻¹' {(x,y)} = F ⁻¹' {(flip i x,flip i y)} := by
      have iff (a b : GeneralCK.Cube n) : flip i a = b ↔ a = flip i b :=
        ⟨fun u => by rw [← u,invol],fun u => by rw [u,invol]⟩
      ext w
      simp [F,G,iff]
    rw [Measure.map_apply mf (measurableSet_singleton _),Measure.map_apply mg
      (measurableSet_singleton _),e,← ofReal_measureReal,← ofReal_measureReal
        (measure_ne_top P (F ⁻¹' {(flip i x,flip i y)})),atom,atom]
    congr 2
    unfold GeneralCK.noiseKernel
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [flip,hj]
  have ms : MeasurableSet (Prod.snd ⁻¹' S : Set (GeneralCK.Cube n × GeneralCK.Cube n)) :=
    (Set.to_countable _).measurableSet
  have a := congrArg (fun μ : Measure (GeneralCK.Cube n × GeneralCK.Cube n) =>
    μ.real (Prod.snd ⁻¹' S)) eq
  simp only [map_measureReal_apply mf ms,map_measureReal_apply mg ms] at a
  exact a

def bit (Y : Ω → GeneralCK.Cube n) (i : Fin n) (b : Bool) := {w | Y w i = b}

lemma fair (h : IsModel P p g X Y C) (i : Fin n) (b : Bool) :
    P.real (bit Y i b) = 1/2 := by
  have e := preserved P h i {y | y i = b}
  have c : (flip i ∘ Y) ⁻¹' {y | y i = b} = (bit Y i b)ᶜ := by
    ext w
    cases b <;> simp [bit,flip]
  have mB : MeasurableSet (bit Y i b) :=
    ((measurable_pi_apply i).comp h.measurable_Y) (measurableSet_singleton b)
  rw [c,probReal_compl_eq_one_sub mB] at e
  change P.real (bit Y i b) = 1 - P.real (bit Y i b) at e
  linarith

lemma pair (h : IsModel P p g X Y C) {i j : Fin n} (hne : i ≠ j) (b c : Bool) :
    P.real (bit Y i b ∩ bit Y j c) = 1/4 := by
  have e := preserved P h j {y | y i = b ∧ y j = c}
  have a : (flip j ∘ Y) ⁻¹' {y | y i = b ∧ y j = c} = bit Y i b \ bit Y j c := by
    ext w
    cases c <;> simp [bit,flip,hne]
  rw [a] at e
  change P.real (bit Y i b ∩ bit Y j c) = P.real (bit Y i b \ bit Y j c) at e
  have mB : MeasurableSet (bit Y j c) :=
    ((measurable_pi_apply j).comp h.measurable_Y) (measurableSet_singleton c)
  linarith [measureReal_inter_add_sdiff (μ := P) (s := bit Y i b) mB, fair P h i b]

end TwoBits82
open TwoBits82

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (g : GeneralCK.Cube n → ℝ)
    (X Y : Ω → GeneralCK.Cube n) (C : Set Ω) (h : IsModel P p g X Y C) :
    ∃ i : Fin n, tsInfo P C (sigma (coordSet Y i)) ⊥ ≤ 1 / 4 := by
  by_contra! hbad
  have heavy (i : Fin n) : ∃ b : Bool, P.real C / 2 + 1/8 < P.real (bit Y i b ∩ C) := by
    have hm : MeasurableSet (coordSet Y i) :=
      ((measurable_pi_apply i).comp h.measurable_Y) (measurableSet_singleton true)
    have he : (coordSet Y i)ᶜ = bit Y i false := by ext w; simp [coordSet,bit]
    have eq := halves P hm h.measurableSet_C (fair P h i true)
    rw [he] at eq
    have hs := hbad i
    rw [eq] at hs
    have part := measureReal_inter_add_sdiff (μ := P) (s := C) hm
    rw [sdiff_eq,he,inter_comm C,inter_comm C] at part
    by_contra! small
    have ht : P.real (coordSet Y i ∩ C) ≤ P.real C / 2 + 1/8 := small true
    have hf := small false
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hf),
      congrArg (fun z : ℝ => z^2) part]
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hne : i ≠ j := by simp [i,j]
  obtain ⟨b,hb⟩ := heavy i
  obtain ⟨c,hc⟩ := heavy j
  have mj : MeasurableSet (bit Y j c) :=
    ((measurable_pi_apply j).comp h.measurable_Y) (measurableSet_singleton c)
  have hu := measureReal_union_add_inter (μ := P) (s := bit Y i b ∩ C)
    (mj.inter h.measurableSet_C)
  have hu' : P.real ((bit Y i b ∩ C) ∪ (bit Y j c ∩ C)) ≤ P.real C :=
    measureReal_mono (union_subset inter_subset_right inter_subset_right)
  have hi' : P.real ((bit Y i b ∩ C) ∩ (bit Y j c ∩ C)) ≤ P.real (bit Y i b ∩ bit Y j c) :=
    measureReal_mono (inter_subset_inter inter_subset_left inter_subset_left)
  linarith [pair P h hne b c]

end
