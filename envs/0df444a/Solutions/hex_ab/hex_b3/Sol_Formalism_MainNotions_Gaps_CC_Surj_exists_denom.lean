-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.exists_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:30:43.024483+00:00
-- url     : https://prove2.me/submissions/423c650d-9339-4e24-a491-18732ab490f7

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_a0.hex_59.Thm_Formalism_MainNotions_Gaps_CC_Surj_algebraMap_coe_mul
import Theorems.hex_b3.hex_a0.Thm_Formalism_MainNotions_Gaps_CC_Surj_smul_int_mem
import Theorems.hex_d8.hex_de.Thm_Formalism_MainNotions_Gaps_CC_Surj_exists_denom_pt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_73.hex_b5.Thm_UpperTheory_Reformulated_B_IntegerDenominator_exists_denom_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution (L M : Submodule (𝓞 E) (n → E))
    (hL : Submodule.span E (L : Set (n → E)) = ⊤) (hM : M.FG) :
    ∃ D : 𝓞 F, D ≠ 0 ∧ ∀ x ∈ M, (algebraMap F E (D : F)) • x ∈ L := by
  classical
  obtain ⟨S, rfl⟩ := hM
  choose D hD0 hD using exists_denom_pt (F := F) L hL
  refine ⟨∏ s ∈ S, D s, Finset.prod_ne_zero_iff.2 fun s _ => hD0 s, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have hx' : x ∈ S := hx
    rw [← Finset.mul_prod_erase S D hx', mul_comm, algebraMap_coe_mul, ← smul_smul]
    exact smul_int_mem L _ (hD x)
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [smul_add]; exact add_mem h h'
  | smul a x _ h =>
    rw [smul_comm]
    exact L.smul_mem a h
end Formalism.MainNotions.Gaps.CC.Surj
