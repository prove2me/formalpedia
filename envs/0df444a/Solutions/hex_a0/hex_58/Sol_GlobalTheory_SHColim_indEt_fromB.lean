-- Prove2me | solution 1 for GlobalTheory.SHColim.indEt_fromB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T02:27:11.53863+00:00
-- url     : https://prove2.me/submissions/09fd50a3-62b1-42b4-be10-7efb49aec161

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_1f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisation
import Definitions.hex_95.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomExtLocalization
import Definitions.hex_e7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleLocalizedPiecesTrans
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
import Definitions.hex_d0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StrictlyHenselianIsColimit
import Theorems.hex_a3.hex_a6.Thm_GlobalTheory_StrictHensUnion_indEtale_localization_of_etale
import Theorems.hex_ff.hex_c9.Thm_GlobalTheory_StrictHensUnion_indEtale_of_algEquiv
import Theorems.hex_1a.hex_78.Thm_GlobalTheory_StrictHensUnion_indEtale_of_directed_union
import Theorems.hex_62.hex_6d.Thm_GlobalTheory_indEtale_localPieces_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.SHColim
attribute [instance] SHD.ring SHD.alg SHD.hens SHD.loc
variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
namespace GlobalTheory.SHColim
theorem _root_.solution (B : Subalgebra ℤ A) : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (fromB B) := by
  letI : Algebra B (O A B) := (fromB B).toAlgebra
  haveI : IsScalarTower B (RB A B) (O A B) := IsScalarTower.of_algebraMap_eq' rfl
  have h1 : Pieces B (RB A B) := ⟨Unit, inferInstance, inferInstance, inferInstance, fun _ => ⊤,
    fun _ _ _ => le_rfl, fun _ => ⟨(), Algebra.mem_top⟩,
    fun _ => ⟨B, inferInstance, inferInstance, inferInstance, pB A B, inferInstance, ⟨Subalgebra.topEquiv.symm⟩⟩⟩
  obtain ⟨ι, _, _, _, Si, hm, hc, hl⟩ := GlobalTheory.indEtale_localPieces_trans B (RB A B) (O A B) h1 (sh A B).pieces
  exact GlobalTheory.StrictHensUnion.indEtale_of_directed_union B (O A B) ι Si hm hc (fun i => by
    obtain ⟨E, _, _, _, q, _, ⟨e⟩⟩ := hl i
    exact GlobalTheory.StrictHensUnion.indEtale_of_algEquiv e
      (GlobalTheory.StrictHensUnion.indEtale_localization_of_etale B E q.primeCompl))
end GlobalTheory.SHColim
