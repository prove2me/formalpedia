-- Prove2me | solution 1 for GlobalTheory.Dieu.Integrality.exists_of_isConn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T05:03:30.723699+00:00
-- url     : https://prove2.me/submissions/00d15caf-6af0-43c4-bfc5-6963a3728e74

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_91.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorThroughIsogenyOfDieudonneRangeLeStatement
import Definitions.hex_ef.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackDualHomEqZeroOfIsEtStatement
import Definitions.hex_ae.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorPropertiesStatement
import Definitions.hex_4e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicPropertiesStatement
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplitting
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Definitions.hex_b4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualIsConnOfIsEtPDivGroup
import Definitions.hex_45.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneIntegralityAndFaithful
import Theorems.hex_c5.hex_04.Thm_P2M_GlobalTheory_Dieu_Integrality_map_id__2ae3f612c7f6
import Theorems.hex_91.hex_6a.Thm_P2M_GlobalTheory_Dieu_Integrality_map_pow_smul__175311f4f99f
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_47.hex_f3.Thm_GlobalTheory_T_exists_factor_through_isogeny_of_dieudonne_range_le
import Theorems.hex_1d.hex_7e.Thm_GlobalTheory_T_pDivisibleGroup_isogeny_basic_properties
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_8e.Thm_P2M_Formalism_L2_Indef_Tree_map_id__e509ab30fe6d
import Theorems.hex_ae.hex_7b.Thm_P2M_GlobalTheory_Dieu_Base_map_id__a18ac2a6fd87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.Integrality
variable {p : ℕ} [Fact p.Prime] (T : Theory p) {k : Type} [Field k] [CharP k p] [PerfectRing k p]
namespace GlobalTheory.Dieu.Integrality
theorem _root_.solution {G H : PDivGroup p k} (hG : G.IsConn) (f : G ⟶ H) (hf : DivP T f) :
    ∃ g : G ⟶ H, f = (p : ℤ_[p]) • g := by
  have hq : IsIsog ((p : ℤ_[p]) ^ 1 • 𝟙 G) := ((GlobalTheory.T.pDivisibleGroup_isogeny_basic_properties p k G).1 1).1
  obtain ⟨g, hg⟩ := GlobalTheory.T.exists_factor_through_isogeny_of_dieudonne_range_le p T k G G H _ f hG hq (by
    rintro x ⟨m, rfl⟩
    obtain ⟨m', hm'⟩ := hf m
    refine ⟨m', ?_⟩
    rw [hm', map_pow_smul', map_id', LinearMap.id_apply, pow_one])
  refine ⟨g, ?_⟩
  rw [← hg, Linear.smul_comp, Category.id_comp, pow_one]
end GlobalTheory.Dieu.Integrality
