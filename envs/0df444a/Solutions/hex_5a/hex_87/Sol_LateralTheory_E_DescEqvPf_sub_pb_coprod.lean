-- Prove2me | solution 1 for LateralTheory.E.DescEqvPf.sub_pb_coprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:33:42.264222+00:00
-- url     : https://prove2.me/submissions/ac9be226-0840-4255-9538-7857d0944145

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_02.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafCover2Of
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Definitions.hex_82.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_DescEqvPf
import Theorems.hex_8f.hex_c4.Thm_LateralTheory_E_DescEqvPf_sub_of_zero
import Theorems.hex_5a.hex_06.Thm_LateralTheory_E_DescEqvPf_chains_zero_of_initial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DescEqvPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.DescEqvPf
theorem _root_.solution (U V : Spc) (F : Shv R) (n : ℤ) :
    Subsingleton (H R (pullback (coprod.inl : U ⟶ U ⨿ V) coprod.inr) F n) := by
  have hP := FinitaryExtensive.isPullback_initial_to_binaryCofan (coprodIsCoprod U V)
  have hI : IsInitial (pullback (coprod.inl : U ⟶ U ⨿ V) coprod.inr) :=
    IsInitial.ofIso initialIsInitial hP.isoPullback
  exact sub_of_zero _ (chains_zero_of_initial _ hI) F n
end LateralTheory.E.DescEqvPf
