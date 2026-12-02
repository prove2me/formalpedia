-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwSecLocPf.twF_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:09.028918+00:00
-- url     : https://prove2.me/submissions/961ff7cd-8504-4581-a774-b9ed0b0b2e95

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_11.hex_2f.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfR
import Theorems.hex_e7.hex_6f.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_loc_mono
import Theorems.hex_3e.hex_44.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_loc_true
import Theorems.hex_7d.hex_00.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_loc_and
import Theorems.hex_6e.hex_fc.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_twF_map_mk
import Theorems.hex_12.hex_80.Thm_LateralTheory_EtaleFoundations_TwSecLocPf_twF_single_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwSecLocPf
namespace LateralTheory.EtaleFoundations.TwSecLocPf
theorem _root_.solution (hZ : ZarPow) (q : ℕ) [NeZero q] (i : ℤ) (V : Scheme.{0}) (ζ : Prim q Γ(V, ⊤))
    (x : (twF q i).obj Γ(V, ⊤)) :
    Loc V fun W h => ∃ c : ℕ, ((twF q i).map h.appTop).hom x =
      c • (Submodule.Quotient.mk (Finsupp.single (ζ.map h.appTop.hom) 1) : (twF q i).obj Γ(W, ⊤)) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction f using Finsupp.induction with
  | zero =>
    refine loc_mono (loc_true V) fun W h _ => ⟨0, ?_⟩
    rw [zero_smul, Submodule.Quotient.mk_zero]
    exact map_zero ((twF q i).map h.appTop).hom
  | single_add ξ b g _ _ ih =>
    refine loc_mono (loc_and (hZ q V ζ ξ) ih) fun W h ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ =>
      ⟨(b.down * ((a ^ i : (ZMod q)ˣ) : ZMod q)).val + c, ?_⟩
    rw [Submodule.Quotient.mk_add]
    refine (map_add ((twF q i).map h.appTop).hom _ _).trans ?_
    rw [hc, twF_map_mk, Finsupp.mapDomain_single,
      twF_single_pow q i _ _ _ a ha b, add_smul]
    rfl
end LateralTheory.EtaleFoundations.TwSecLocPf
