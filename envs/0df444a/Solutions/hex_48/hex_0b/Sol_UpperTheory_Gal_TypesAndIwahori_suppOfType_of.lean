-- Prove2me | solution 1 for UpperTheory.Gal.TypesAndIwahori.suppOfType_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:54:10.372626+00:00
-- url     : https://prove2.me/submissions/b20d852b-7a04-444e-83d4-cd00e07425a3

import Mathlib
import Definitions.hex_78.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_TorusScalar
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_45.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_SuppOfTypeOf
import Theorems.hex_79.hex_1b.Thm_UpperTheory_Gal_TypesAndIwahori_lifts
import Theorems.hex_f4.hex_57.Thm_GlobalTheory_LocGL_valuation_eq_one_iff
import Theorems.hex_77.hex_13.Thm_GlobalTheory_TameIwahori_exists_prinSeries
import Theorems.hex_3d.hex_40.Thm_GlobalTheory_TameIwahori_isCuspSupport_of_prinSeries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TypesAndIwahori
namespace UpperTheory.Gal.TypesAndIwahori
theorem _root_.solution (L : Loc) (h1 : TypeToIw) : SuppOfType := by
  intro k _ _ _ _ _ N s d hd V _ _ π hsm hirr θ hθ
  obtain ⟨v, hv0, hv⟩ := hθ
  choose μ hμ using fun a => (lifts k).2.1 (θ a)
  have hIw := h1 k N s d hd V π θ μ hμ v hv
  obtain ⟨ψ, hψ1, -, hψ3⟩ := GlobalTheory.TameIwahori.exists_prinSeries L.bz L.dzj
    (GlobalTheory.SplitRead.Irr.mk V π hsm hirr) (fun i => (lifts k).1 _ _ (hμ _)) hv0 hIw
  have hψ : ∀ i, IsTameLift (ψ i) (θ (blockOf d hd i)) := by
    intro i u
    rw [hψ1 i _ (valuation_eq_one_iff.mpr ⟨u, rfl⟩)]
    exact hμ _ u
  exact ⟨ψ, hψ, GlobalTheory.TameIwahori.isCuspSupport_of_prinSeries (GlobalTheory.SplitRead.Irr.mk V π hsm hirr)
    (fun i => (lifts k).1 _ _ (hψ i)) hψ3⟩
end UpperTheory.Gal.TypesAndIwahori
