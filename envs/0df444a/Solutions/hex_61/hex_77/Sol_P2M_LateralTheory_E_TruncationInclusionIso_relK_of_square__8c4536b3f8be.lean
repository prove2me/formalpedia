-- Prove2me | solution 1 for P2M_LateralTheory_E_TruncationInclusionIso_relK_of_square__8c4536b3f8be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:04:58.756529+00:00
-- url     : https://prove2.me/submissions/fd4ed01f-5f2d-41eb-a58a-4d1fab7fde46

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
import Theorems.hex_b5.hex_34.Thm_LateralTheory_E_TruncPf_pull_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf LateralTheory.E.TruncPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncationInclusionIso
variable (R : Type) [CommRing R] (F : Shv R)
namespace LateralTheory.E.TruncationInclusionIso
theorem _root_.solution {K L K' L' : Cx R} (f : K ⟶ L) (f' : K' ⟶ L') (g : K' ⟶ K) (h : L' ⟶ L)
    (w : f' ≫ h = g ≫ f) (n : ℤ)
    (hg : ∀ m : ℤ, m ≤ n → Function.Bijective (HK.pull R g F m))
    (hh : ∀ m : ℤ, m ≤ n → Function.Bijective (HK.pull R h F m))
    (hf' : RelK R F n f') : RelK R F n f := by
  have key : ∀ (m : ℤ) (z : HK R L F m),
      HK.pull R f' F m (HK.pull R h F m z) = HK.pull R g F m (HK.pull R f F m z) := by
    intro m z
    rw [← LateralTheory.E.TruncPf.pull_comp, ← LateralTheory.E.TruncPf.pull_comp, w]
  refine ⟨fun m hm y => ?_, fun x1 x2 hx => ?_⟩
  · obtain ⟨z', hz'⟩ := hf'.1 m hm (HK.pull R g F m y)
    obtain ⟨z, rfl⟩ := (hh m (by omega)).2 z'
    exact ⟨z, (hg m (by omega)).1 ((key m z).symm.trans hz')⟩
  · apply (hh n le_rfl).1
    apply hf'.2
    rw [key, key, hx]
end LateralTheory.E.TruncationInclusionIso
