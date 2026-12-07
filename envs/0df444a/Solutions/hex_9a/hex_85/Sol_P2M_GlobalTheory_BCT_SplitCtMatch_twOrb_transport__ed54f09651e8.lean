-- Prove2me | solution 1 for P2M_GlobalTheory_BCT_SplitCtMatch_twOrb_transport__ed54f09651e8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:46.973923+00:00
-- url     : https://prove2.me/submissions/1a029332-3312-4d29-a7d3-3442a5fa992f

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTermStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_c4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparable
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Theorems.hex_bd.hex_36.Thm_P2M_GlobalTheory_BCT_SplitCtMatch_twCent_mem__8592c7b78e62
import Theorems.hex_f1.hex_cd.Thm_P2M_GlobalTheory_BCT_SplitCtMatch_summand_map__9bf84be25af5
import Theorems.hex_d3.hex_06.Thm_P2M_GlobalTheory_BCT_SplitCtMatch_dcMap_bij__5d85c698a1d3
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_43.hex_d1.Thm_GlobalTheory_BCT_OrbProd_twOrb_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_03.hex_6a.Thm_GlobalTheory_TwOrbConj_summand_rep
import Theorems.hex_f9.hex_c8.Thm_GlobalTheory_TwOrbConj_twOrb_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.SplitCtMatch
open GlobalTheory.TwOrbConj
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
namespace GlobalTheory.BCT.SplitCtMatch
theorem _root_.solution [IsTopologicalGroup G] [IsTopologicalGroup H] (e : G ≃ₜ* H) (θ : G →* G) (θ' : H →* H)
    (K : Subgroup G) (K' : Subgroup H) (δ : G) (f : G → ℂ) (f' : H → ℂ) (he : ∀ g, e (θ g) = θ' (e g))
    (hK : ∀ g, g ∈ K ↔ e g ∈ K') (hf : ∀ g, f' (e g) = f g) : twOrb θ K δ f = twOrb θ' K' (e δ) f' := by
  have hT := twCent_mem' e θ θ' he δ
  rw [twOrb_eq, twOrb_eq,
    ← finsum_comp_equiv (Equiv.ofBijective _ (dcMap_bij' e (twCent θ δ) K (twCent θ' (e δ)) K' hT hK))]
  refine finsum_congr fun q => ?_
  obtain ⟨a, b, ha, hb, hab⟩ := DoubleCoset.mk_out_eq_mul (twCent θ' (e δ)) K' (e (Quotient.out q))
  have e2 : Quotient.out (Equiv.ofBijective _ (dcMap_bij' e (twCent θ δ) K (twCent θ' (e δ)) K' hT hK) q) =
      a * e (Quotient.out q) * b := hab
  rw [e2, summand_rep θ' K' (e δ) f' _ ha hb, summand_map' e θ θ' K K' δ f f' he hK hf]
end GlobalTheory.BCT.SplitCtMatch
