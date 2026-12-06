-- Prove2me | solution 1 for GlobalTheory.T.equivariantFunction_eq_finsum_doubleCosetSections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:54:04.206174+00:00
-- url     : https://prove2.me/submissions/00c1f659-af4e-4823-bf1d-3e03cf0225d2

import Mathlib
import Definitions.hex_98.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantFunctionEqFinsumDoubleCosetSections
import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_7e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantFunctionEqFinsumDoubleCosetSectionsStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_23.hex_2a.Thm_GlobalTheory_BCT_TraceBlocks_eqvM_eq_finsum_secM
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G H V : Type) [Group G] [Group H] [AddCommGroup V] [Module ℂ V] (ι : H →* G), Function.Injective ι → ∀ (ρ : Representation ℂ H V) (K' : Subgroup G), Finite (DoubleCoset.Quotient (ι.range : Set G) (K' : Set G)) → (∀ x : G, Finite (ι.range ⊓ K'.map (MulAut.conj x).toMonoidHom : Subgroup G)) → ∀ φ ∈ eqvM ι ρ K', ∑ᶠ q : DoubleCoset.Quotient (ι.range : Set G) (K' : Set G), secM ι ρ K' (Quotient.out q) (φ (Quotient.out q)) = φ := by
  first | exact @GlobalTheory.BCT.TraceBlocks.eqvM_eq_finsum_secM | exact GlobalTheory.BCT.TraceBlocks.eqvM_eq_finsum_secM | (intros; apply GlobalTheory.BCT.TraceBlocks.eqvM_eq_finsum_secM <;> assumption)
end _root_.GlobalTheory.T
