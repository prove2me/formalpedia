-- Prove2me | solution 1 for GlobalTheory.Mem.Top.TypesTrue.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:44:54.76966+00:00
-- url     : https://prove2.me/submissions/3e34ea9a-3039-4619-97d9-7ba135fd0af9

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaOfOfIsCharLab
import Definitions.hex_80.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsRest
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacter
import Definitions.hex_93.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaData
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZOfCoeffMem
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Theorems.hex_9e.hex_77.Thm_GlobalTheory_Mem_Top_TypesTrue_typeIdempotent_coeff_across_layers
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.Mem.TypePl NumberField IsDedekindDomain Polynomial
variable {R : Ranks} {H : Host R} {what₂ rows' : Rows.Data R} {N : NData R H what₂} {N' : NData R H rows'}
  {A : NAut N} {A' : NAut N'}
attribute [local instance] factType
namespace GlobalTheory.Mem.Top
namespace TypesTrue
theorem _root_.solution {T : NTypes A} {T' : NTypes A'} {P : PiBar H} {W : Omg H} (h : TypesTrue T P W)
    (h' : TypesTrue T' P W) {Γ Pg : Type} [Group Γ] {κ Y : Pg → Type} [∀ p, CommRing (κ p)] (c : Γ → ℂ)
    (Q : Fin 2 → Pg → Prop) (eG : Γ → ∀ p, Y p)
    (act : ∀ (k : Fin 2) (p : Pg), (ZMod (H.g k) ≃+* κ p) → GL (Fin R.r) (ZMod (H.g k)) → Y p)
    (hr : ∃ (eR : Γ ≃* G0g N) (plg : (Σ k : Fin 2, N.PlG k) ≃ Pg) (iso : ∀ kv, ZMod (H.g kv.1) ≃+* κ (plg kv)),
      (∀ g, c g = T.e0.coeff (eR g)) ∧ (∀ kv, Q kv.1 (plg kv)) ∧
        ∀ g kv, eG g (plg kv) = act kv.1 (plg kv) (iso kv) (eR g kv)) :
    ∃ (eR : Γ ≃* G0g N') (plg : (Σ k : Fin 2, N'.PlG k) ≃ Pg) (iso : ∀ kv, ZMod (H.g kv.1) ≃+* κ (plg kv)),
      (∀ g, c g = T'.e0.coeff (eR g)) ∧ (∀ kv, Q kv.1 (plg kv)) ∧
        ∀ g kv, eG g (plg kv) = act kv.1 (plg kv) (iso kv) (eR g kv) := by
  obtain ⟨eR, plg, iso, h1, h2, h3⟩ := hr
  exact ⟨eR.trans (grpEquiv A A'), (Equiv.sigmaCongrRight fun k => (plEquiv A A' k).symm).trans plg,
    fun kv => iso ⟨kv.1, (plEquiv A A' kv.1).symm kv.2⟩, fun g => (h1 g).trans (h.typeIdempotent_coeff_across_layers h' (eR g)).symm,
    fun kv => h2 ⟨kv.1, (plEquiv A A' kv.1).symm kv.2⟩, fun g kv => h3 g ⟨kv.1, (plEquiv A A' kv.1).symm kv.2⟩⟩
end TypesTrue
end GlobalTheory.Mem.Top
