-- Prove2me | solution 1 for GlobalTheory.Ord2.descS_resCoc_toGS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T12:24:54.983183+00:00
-- url     : https://prove2.me/submissions/964484b4-4dc4-4ca1-be08-f37212c0e6e2

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResPlaneSmulEqZero
import Theorems.hex_20.hex_bc.Thm_GlobalTheory_Ord2_resCoc_mul_ker
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2
theorem _root_.solution (c : Coef l) (W : R2 Ω l) (S : Finset Pl) (A : ValuationSubring Ω)
    (hO : ∀ s i j, mat W s i j ∈ c.O) (hN : ∀ a ∈ (toGS Ω (S : Set Pl)).ker, W a = 1)
    {z : G ℚ Ω → Fin 2 → Qbar l} (hz : z ∈ divSelCoc c W S A) (y : Fin 2 → Qbar l)
    (hzy : ∀ s i, (l : Qbar l) * z s i - (mat W s *ᵥ y - y) i ∈ c.O) (s : G ℚ Ω) :
    descS S (resCoc c W z y) (toGS Ω (S : Set Pl) s) = resCoc c W z y s := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (NS Ω (S : Set Pl)) s
  show resCoc c W z y ((toGS Ω (S : Set Pl) s).out) = _
  have e : (toGS Ω (S : Set Pl) s).out = s * h := hh
  rw [e]
  exact resCoc_mul_ker c W S A hO hN hz y hzy s h ((QuotientGroup.eq_one_iff (h : G ℚ Ω)).2 h.2)
end GlobalTheory.Ord2
