-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.finiteAdelicChar_eq_finprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:16.870205+00:00
-- url     : https://prove2.me/submissions/7836aa58-a587-4205-835e-bb17bf41f860

import Mathlib
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Theorems.hex_52.hex_c1.Thm_GroundTheory_Global_adelicChar_eq_prod
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_3d.hex_62.Thm_GroundTheory_Global_finiteAdelicChar_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd



set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding Matrix
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal ValuativeRel nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global GroundTheory.LocalField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution (a : FiniteAdeleRing (𝓞 K) K) :
    (finiteAdelicChar K a : ℂ) = ∏ᶠ v, (localAdelicChar K v (a v) : ℂ) := by
  rw [finiteAdelicChar_apply, adelicChar_eq_prod, finiteAdeleInr_fst, finiteAdeleInr_snd]
  have h0 : ∏ w : InfinitePlace K, infiniteAdelicChar K w ((0 : InfiniteAdeleRing K) w) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by
      rw [show (0 : InfiniteAdeleRing K) w = 0 from rfl, AddChar.map_zero_eq_one]
  rw [h0, one_mul]
  exact MonoidHom.map_finprod_of_preimage_one Circle.coeHom (fun x hx ↦ Subtype.ext hx) _
end GroundTheory.Automorphic.GJStandardL
