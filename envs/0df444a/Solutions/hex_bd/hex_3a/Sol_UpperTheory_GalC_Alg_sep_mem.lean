-- Prove2me | solution 1 for UpperTheory.GalC.Alg.sep_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:18:53.492487+00:00
-- url     : https://prove2.me/submissions/b52dfe2e-0d3f-446f-9192-2b8a97c30dea

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_d1.hex_55.Thm_UpperTheory_GalC_Alg_mem_eig
import Theorems.hex_95.hex_56.Thm_UpperTheory_GalC_Alg_act_mul_K
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
namespace UpperTheory.GalC.Alg
theorem _root_.solution {x : X} {f : T} (hf : ∀ y, y ≠ x → (f : X → O) y = 0) (v : FractionRing O ⊗[O] M) :
    (act f).baseChange (FractionRing O) v ∈ heckeEig T act x := by
  rw [mem_eig]
  intro g
  have e : g * f = (g : X → O) x • f := by
    apply Subtype.ext
    funext y
    by_cases hy : y = x
    · subst hy; simp
    · simp [hf y hy]
  rw [act_mul_K, e, map_smul, LinearMap.baseChange_smul, LinearMap.smul_apply, algebraMap_smul]
end UpperTheory.GalC.Alg
