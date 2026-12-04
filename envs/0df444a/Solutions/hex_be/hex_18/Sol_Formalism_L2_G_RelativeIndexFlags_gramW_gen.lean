-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.gramW_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:41:10.288895+00:00
-- url     : https://prove2.me/submissions/5e83ec95-8688-463c-af5d-db42d756d397

import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Definitions.hex_6e.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_G_RelativeIndexFlags_loc_facts
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_37.hex_3a.Thm_Formalism_GM_GammaExpansion_IsPD_mul
import Theorems.hex_be.hex_78.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_mul
import Theorems.hex_ca.hex_8d.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mul
import Theorems.hex_18.hex_a4.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_f5.hex_fa.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_mul
import Theorems.hex_4b.hex_c2.Thm_Formalism_L2_G_RelativeIndexFlags_gramInv_intV
import Theorems.hex_c2.hex_bc.Thm_Formalism_L2_G_RelativeIndexFlags_gram_intV
import Theorems.hex_e8.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_mul
import Theorems.hex_7a.hex_e9.Thm_Formalism_MainNotions_Gaps_Loc_fst_int
import Theorems.hex_bd.hex_de.Thm_Formalism_MainNotions_LemmaBAlt_HomD_mul
import Theorems.hex_0f.hex_e3.Thm_Formalism_MainNotions_PlaneGram_Slope_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
variable {p : ℕ} {G : GAtP p}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (S : StepLevel F E σ J T f bad) (A : LocAt F E n G) (hW : LocInt A) (hp : p.Prime) (hT : ¬ p ∣ T)
    (halg : ∀ v (a : (A.pl v).1.adicCompletion F), A.spl v ((1 : E) ⊗ₜ[F] a) = (a, a)) (hJ : IsUnit J.det)
    (Lc : Submodule (𝓞 E) (Fin n → E)) (y : UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (hy : ∀ x, x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F Lc ↔
      ((y.1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat F S.Lb)
    (hle : ∀ x ∈ Lc, x ∈ dualSet (σ : E →+* E) J Lc)
    (B' : GL (Fin n) E) (hB' : IsLocBasis p (dualSet (σ : E →+* E) J Lc) B') (v : Fin G.P.nV) (a b : Fin n) :
    A.iw v ((cT (σ : E →+* E) B'.1 * J * B'.1) a b) ∈ Set.range (algebraMap (G.P.W v) (G.P.Qq v)) ∧
      A.iw v ((cT (σ : E →+* E) B'.1 * J * B'.1)⁻¹ a b) ∈ Set.range (algebraMap (G.P.W v) (G.P.Qq v)) := by
  have hsd := (loc_facts S (A.pl v).1 hp (A.pl v).2 hT Lc y hy hle B' hB').1
  have hG : IsUnit (cT (σ : E →+* E) (B' : Matrix (Fin n) (Fin n) E) * J * (B' : Matrix (Fin n) (Fin n) E)).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    refine (IsUnit.mul ?_ hJ).mul ((Matrix.isUnit_iff_isUnit_det _).1 B'.isUnit)
    have h0 := (Matrix.isUnit_iff_isUnit_det _).1 (bc (σ : E →+* E) B').isUnit
    show IsUnit (((bc (σ : E →+* E) B' : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)ᵀ).det
    rw [Matrix.det_transpose]
    exact h0
  have key : ∀ x : E, inclE (F := F) ((A.pl v).1.adicCompletion F) x ∈ intV E (A.pl v).1 →
      A.iw v x ∈ Set.range (algebraMap (G.P.W v) (G.P.Qq v)) := by
    intro x hx
    refine (hW v _).2 ?_
    have e : A.eQ v (A.iw v x) = (A.spl v (inclE (F := F) ((A.pl v).1.adicCompletion F) x)).1 :=
      (A.eQ v).apply_symm_apply _
    rw [e]
    exact Formalism.MainNotions.Gaps.Loc.fst_int (A.pl v).1 (A.spl v) (halg v) _ hx
  exact ⟨key _ (gram_intV (A.pl v).1 B' hsd a b), key _ (gramInv_intV (A.pl v).1 B' hsd hG a b)⟩
end Formalism.L2.G.RelativeIndexFlags
