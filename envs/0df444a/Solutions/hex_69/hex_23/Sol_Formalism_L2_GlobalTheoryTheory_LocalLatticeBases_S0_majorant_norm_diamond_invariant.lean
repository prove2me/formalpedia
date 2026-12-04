-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.majorant_norm_diamond_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:38:14.070483+00:00
-- url     : https://prove2.me/submissions/9e57ed8a-8463-4d25-8abd-13bad4235c63

import Definitions.hex_fb.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_MetricDisjointSupportOrthogonal
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_b6.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_ee.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PolynomialFunctionFrameTranslate
import Theorems.hex_16.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_value_root_of_unity
import Theorems.hex_ad.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_polynomial_rep_translate_rho
import Theorems.hex_e9.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_residue_eval_translate_rho
import Theorems.hex_4e.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_polynomial_rep_residue_eval
import Theorems.hex_b0.hex_12.Thm_Formalism_BasicNotions_factWtZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_96.hex_03.Thm_Formalism_L2_Forms_exists_isON_of_gram
import Theorems.hex_fb.hex_7f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_frame_translate_is_orthonormal
import Theorems.hex_75.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_polynomial_rep_of_rational_form
import Theorems.hex_42.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frame_translate_is_orthonormal
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical Formalism.UG IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tf : Forms0 D u) (hC : ChiFin0 Tf) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (v : (D.mem u).A.vT)
    (a : ((D.mem u).A.Fv v)ˣ) (x : ((D.fm u).lat 0).V) (s : D.what₂.LL →+* ℂ) :
    (majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X (InfinitePlace.mk s) (t2sRv v a x) (t2sRv v a x)).re =
      (majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X (InfinitePlace.mk s) x x).re := by
  obtain ⟨C, hC', -, -⟩ := (Tf.val 0 (Nat.zero_le _) rfl).de
  obtain ⟨o, ho⟩ := exists_isON_of_gram (sigD D : D.host.E →+* D.host.E) (embS D s)
    (fun τ x => D.sp.cm.cmUnram.2.1 (embS D s τ) x) (gramN D 0 (Nat.zero_le _)) C hC'
  obtain ⟨Px, -, hPx⟩ := polynomial_rep_of_rational_form Tf x
  choose γ hγ r hr hval using fun c => diamond_value_root_of_unity Tf hC v a c
  have hrep : ∀ c z, (D.fm u).emb 0 (t2sRv v a x) c z = fnOf _ (shiftOf (lamT u 0)) 1
      (MvPolynomial.map D.what₂.embLL (t2iP (u := u) (γ c) (r c) (Px ((D.fm u).dil 0 v a c))))
      ((Tf.val 0 (Nat.zero_le _) rfl).eY z) := by
    intro c z
    rw [hval c x z, hPx, Equiv.apply_symm_apply, polynomial_rep_translate_rho]
  have hwt : ∀ c, (D.mem u).C.wt 0 c = 1 := fun c => Formalism.BasicNotions.factWtZero _ _ _ (D.mem u).C hS c
  rw [Tf.norm 0 (Nat.zero_le _) rfl s _ _ hrep o ho, Tf.norm 0 (Nat.zero_le _) rfl s x Px hPx o ho]
  conv_rhs => rw [← Equiv.sum_comp (t2iDil v a)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e1 := residue_eval_translate_rho (u := u) (γ c) (hγ c) (r c) (hr c) (Px ((D.fm u).dil 0 v a c)) s o c
  have ho' := frame_translate_is_orthonormal (embS D s) (fun τ x => D.sp.cm.cmUnram.2.1 (embS D s τ) x) (γ c) (hγ c) o ho
  have e2 := polynomial_rep_residue_eval Tf hS x ((D.fm u).dil 0 v a c) (Px ((D.fm u).dil 0 v a c)) (hPx _) s _ ho'
  have e3 := polynomial_rep_residue_eval Tf hS x ((D.fm u).dil 0 v a c) (Px ((D.fm u).dil 0 v a c)) (hPx _) s o ho
  have e4 : ∀ (o' : Frames (gramC (gramN D 0 (Nat.zero_le _)) (embS D s))) P,
      t2iT (u := u) s o' c P = t2iT s o' ((D.fm u).dil 0 v a c) P := by
    intro o' P; unfold t2iT; rw [hwt, hwt]
  change t2iT s o c _ = t2iT s o ((D.fm u).dil 0 v a c) _
  rw [e1, e4, ← e2, e3]
  rfl
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
