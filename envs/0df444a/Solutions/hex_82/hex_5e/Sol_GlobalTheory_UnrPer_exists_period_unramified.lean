-- Prove2me | solution 1 for GlobalTheory.UnrPer.exists_period_unramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:37:21.029942+00:00
-- url     : https://prove2.me/submissions/6375d864-44f1-4248-a165-6d9f5953129f

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOne
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_42.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePeriodUnramifiedRep
import Theorems.hex_60.hex_44.Thm_GlobalTheory_ExpImage_exists_lifts_of_norm_le_one
import Theorems.hex_a3.hex_87.Thm_GlobalTheory_UnrPer_coe_one_apply
import Theorems.hex_ff.hex_36.Thm_GlobalTheory_UnrPer_exists_solution
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_UnrPer_norm_le_inv_of_lt_one_kur
import Theorems.hex_88.hex_6b.Thm_GlobalTheory_UnrPer_pow_dvd_of_lift
import Theorems.hex_6c.hex_20.Thm_GlobalTheory_UnramifiedCrys_compactSpace_GK
import Theorems.hex_1a.hex_39.Thm_GlobalTheory_UnramifiedCrys_eventually_actT_eq
import Theorems.hex_a0.hex_2e.Thm_GlobalTheory_UnramifiedCrys_norm_sub_lt_one_of_fix
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
namespace GlobalTheory.Pst
section Unram
variable {l : ℕ} [Fact l.Prime]
end Unram
end GlobalTheory.Pst
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Topology
open GlobalTheory GlobalTheory.UnrPer
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.UnramifiedCrys
open scoped Formalism.Per
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (r : ℕ) (ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)),
    IsRat r ρ → (∀ g ∈ IK K, ρ g = 1) →
    (∀ g i j, ‖(((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l) - (1 : Matrix n n (Om l)) i j‖ < 1) →
    ∃ Q : GL n P.R.B, ∀ g : ↥(GK K), (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) *
      (Q : Matrix n n P.R.B).map (P.actQ (g : GQ l)) = Q := by
  intro l _ P AI T n _ _ K r ρ hρ hI hn
  haveI := compactSpace_GK K
  let σ : ↥(GK K) →* (OCb l ≃+* OCb l) := AI.actT.comp (GK K).subtype
  have hopen : ∀ (y : OCb l) (m : ℕ), 0 < m → y ^ l ^ m = y → ∀ᶠ g in 𝓝 (1 : ↥(GK K)), σ g y = y :=
    fun y m hm hy => (continuous_subtype_val.tendsto (1 : ↥(GK K))).eventually
      (eventually_actT_eq AI y m hm hy)

  let M : ↥(GK K) → Matrix n n ↥(MaximalUnramifiedExtension l) := fun g => (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) - 1
  have hKρ : ∀ g i j, (((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l) ∈ K.1 :=
    fun g i j => hρ.le _ (hρ.rat g i j)
  have hK1 : ∀ i j, (((1 : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l) ∈ K.1 := fun i j => by
    rw [coe_one_apply, Matrix.one_apply]
    split_ifs
    · exact K.1.one_mem
    · exact K.1.zero_mem
  have hKM : ∀ g i j, ((M g i j : ↥(MaximalUnramifiedExtension l)) : Om l) ∈ K.1 := fun g i j => by
    simp only [M, Matrix.sub_apply]
    push_cast
    exact K.1.sub_mem (hKρ g i j) (hK1 i j)
  have hnM : ∀ g i j, ‖((M g i j : ↥(MaximalUnramifiedExtension l)) : Om l)‖ < 1 := fun g i j => by
    simp only [M, Matrix.sub_apply]
    push_cast
    rw [coe_one_apply]
    exact hn g i j
  have hnρ : ∀ g i j, ‖(((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l)‖ ≤ 1 := fun g i j => by
    have e : (((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l) =
        ((M g i j : ↥(MaximalUnramifiedExtension l)) : Om l) + (((1 : Matrix n n ↥(MaximalUnramifiedExtension l)) i j : ↥(MaximalUnramifiedExtension l)) : Om l) := by
      simp [M]
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hnM g i j).le ?_)
    rw [coe_one_apply, Matrix.one_apply]
    split_ifs <;> simp

  have hlift : ∀ g i j, ∃ w : Ainf l, AI.ιA w = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B ((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j) :=
    fun g i j => by
      obtain ⟨w, hw⟩ := GlobalTheory.ExpImage.exists_lifts_of_norm_le_one l P AI T K
        ⟨_, hKρ g i j, ((ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) i j).2⟩ (hnρ g i j)
      exact ⟨w, hw⟩
  choose w hw using hlift
  let A : ↥(GK K) → Matrix n n (Ainf l) := fun g => Matrix.of (w g)
  have hιA : ∀ g, AI.ιA.mapMatrix (A g) = (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B).mapMatrix (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l)) :=
    fun g => Matrix.ext fun i j => hw g i j
  have hinj : Function.Injective (AI.ιA.mapMatrix : Matrix n n (Ainf l) →+* Matrix n n P.R.B) :=
    fun X Y h => Matrix.ext fun i j => AI.ιA_inj (congrFun (congrFun h i) j)
  have hact : ∀ (g : ↥(GK K)) (X : Matrix n n (Ainf l)),
      AI.ιA.mapMatrix (act σ g X) = (AI.ιA.mapMatrix X).map (P.actQ (g : GQ l)) :=
    fun g X => Matrix.ext fun i j => AI.ιA_act (g : GQ l) (X i j)
  have hfix : ∀ g h : ↥(GK K), ((algebraMap ↥(MaximalUnramifiedExtension l) P.R.B).mapMatrix (ρ h : Matrix n n ↥(MaximalUnramifiedExtension l))).map (P.actQ (g : GQ l)) =
      (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B).mapMatrix (ρ h : Matrix n n ↥(MaximalUnramifiedExtension l)) :=
    fun g h => Matrix.ext fun i j => P.actQ_Kur _ _ _ (mem_GK.1 g.2 _ (hKρ h i j))
  have hA : ∀ g h, A (g * h) = A g * act σ g (A h) := by
    intro g h
    apply hinj
    rw [map_mul, hact, hιA, hιA, hιA, hfix, map_mul, Units.val_mul, map_mul]
  have hιA1 : ∀ g, AI.ιA.mapMatrix (A g - 1) = (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B).mapMatrix (M g) := by
    intro g
    rw [map_sub, map_one, hιA, map_sub, map_one]
  have hdiv : ∀ g (N : ℕ), (∀ i j, ‖((M g i j : ↥(MaximalUnramifiedExtension l)) : Om l)‖ ≤ (l : ℝ) ^ (-(N : ℤ))) →
      Dv l N (A g - 1) := fun g N hN i j =>
    pow_dvd_of_lift AI T K (M g i j) (hKM g i j) N (hN i j) _
      (congrFun (congrFun (hιA1 g) i) j)
  have h1 : ∀ g, Dv l 1 (A g - 1) := fun g =>
    hdiv g 1 fun i j => by exact_mod_cast norm_le_inv_of_lt_one_kur _ (hnM g i j)
  have hJ : ∀ N, ∀ᶠ g in 𝓝ˢ (Jset l σ), Dv l N (A g - 1) := by
    intro N
    let U : Set ↥(GK K) := ⋂ i, ⋂ j, {g | ‖((M g i j : ↥(MaximalUnramifiedExtension l)) : Om l)‖ < (l : ℝ) ^ (-(N : ℤ))}
    have hU : IsOpen U := by
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      have hc : Continuous fun g : ↥(GK K) => ((M g i j : ↥(MaximalUnramifiedExtension l)) : Om l) := by
        simp only [M, Matrix.sub_apply]
        push_cast
        exact (hρ.cont i j).sub continuous_const
      exact isOpen_lt hc.norm continuous_const
    have hJU : Jset l σ ⊆ U := by
      intro g hg
      have hgI : g ∈ IK K := Subgroup.subset_closure fun x hx =>
        norm_sub_lt_one_of_fix AI g (fun m hm y hy => hg m hm y hy) x hx
      simp only [U, Set.mem_iInter, Set.mem_setOf_eq]
      intro i j
      have : M g = 0 := by simp [M, hI g hgI]
      rw [this]
      simp only [Matrix.zero_apply, ZeroMemClass.coe_zero, norm_zero]
      have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
      positivity
    filter_upwards [hU.mem_nhdsSet.2 hJU] with g hg
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq] at hg
    exact hdiv g N fun i j => (hg i j).le
  obtain ⟨Q₀, hQdet, hQ⟩ := exists_solution σ hopen A hA h1 hJ
  have hQu : IsUnit (AI.ιA.mapMatrix Q₀) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hQdet.map _
  refine ⟨hQu.unit, fun g => ?_⟩
  rw [IsUnit.unit_spec, ← hact, ← RingHom.mapMatrix_apply, ← hιA, ← map_mul, hQ]
