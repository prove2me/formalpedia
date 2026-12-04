-- Prove2me | solution 1 for GlobalTheory.Conormal.isVB_conormal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:37.982085+00:00
-- url     : https://prove2.me/submissions/200775fc-54cd-4a9d-aef9-c02a998b7c43

import Mathlib
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Theorems.hex_1d.hex_11.Thm_GlobalTheory_Conormal_isAffineOpen_and_isPushout
import Theorems.hex_fa.hex_4e.Thm_GlobalTheory_Conormal_exists_isChart_inf
import Theorems.hex_06.hex_d2.Thm_GlobalTheory_AugCot_nonempty_basis_of_isStandardSmoothOfRelativeDimension
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_9f.hex_08.Thm_GlobalTheory_VB_Summand_isFrame_of_affine_basis
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self homOfLinear homOfLinear_app)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections appLEAlgebra)
open GlobalTheory.DualPull (adj adj_app pull_ext appLE_resG resG_appLE)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.Conormal
variable {S S' S'' X X' X'' : Scheme.{0}}
variable {π : X ⟶ S} {e : S ⟶ X} {F F' : S.Modules} {U V V' : S.Opens} {W W' : X.Opens}
variable (he : e ≫ π = 𝟙 S)
include he
namespace GlobalTheory.Conormal
theorem _root_.solution [QuasiCompact e] (n : ℕ) [h : SmoothOfRelativeDimension n π] :
    IsVB (conormal e) n := fun x => by
  obtain ⟨U, hU, W, hW, hx, k, hs⟩ := h.exists_isStandardSmoothOfRelativeDimension (e x)
  obtain ⟨U', hx', -, hle, c⟩ := exists_isChart_inf he hU hW k hx (V := ⊤) trivial
  have po := (isAffineOpen_and_isPushout (IsPullback.id_horiz π) hU c.affine_base hW hle k).2
  letI := c.algebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n Γ(S, U') Γ(X, W ⊓ π ⁻¹ᵁ U') :=
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      (RingHom.isStandardSmoothOfRelativeDimension_isStableUnderBaseChange n)).of_isPushout
      po.flip hs
  obtain ⟨b⟩ := AugCot.nonempty_basis_of_isStandardSmoothOfRelativeDimension (c.aug he) n
  exact ⟨U', _, hx', Summand.isFrame_of_affine_basis c.affine_base (b.map (c.augCotEquiv he))⟩
end GlobalTheory.Conormal
