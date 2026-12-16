-- Prove2me | solution 1 for Formalism.L2.G.TwTie0.class_local_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:32:08.106988+00:00
-- url     : https://prove2.me/submissions/9eeed4d7-57be-4860-9f13-d6b54c1fa206

import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Theorems.hex_fd.hex_c0.Thm_Formalism_L2_G_Cmp_Fib_cls_iff
import Theorems.hex_53.hex_f2.Thm_Formalism_L2_G_Cmp_Fib_cls_surj
import Theorems.hex_5f.hex_43.Thm_Formalism_L2_G_Cmp_clsR_iff
import Theorems.hex_50.hex_57.Thm_Formalism_L2_G_Cmp_clsR_surj
import Theorems.hex_8e.hex_b8.Thm_Formalism_L2_G_Cmp_stab_card
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_16.hex_42.Thm_Formalism_L2_G_Triv_card_stab
import Theorems.hex_a0.hex_6c.Thm_Formalism_L2_G_isUnit_det_gram0
import Theorems.hex_a1.hex_28.Thm_Formalism_L2_Herm_ClassTie_card_stab
import Theorems.hex_56.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dom
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.TwTie0
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G.TwTie0
theorem _root_.solution (D : D7) (H : LevelData D) (u : D.what₂.Word) {p : ℕ} {X : Type} (e : (D.mem u).C.cls 0 ≃ X)
    {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {n' : ℕ} {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w0 : O}
    (hS : Formalism.MainNotions.G.HidaSetting p n' W Qq O Kf ι σ j w0) (nV r m : ℕ)
    (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ) (dom : ∀ v, IsDominant (lam0 v)) (hk : m + 1 = D.R.k)
    (I : LocId (H u) p nV W Qq) (ψ : Formalism.L2.Herm.awayFrom₂ (H u) p →* Oˣ) (e' : ℕ) (hH : Cmp.HypAtP I)
    (G : GAtP p) (hG : G = gatOfLevelP (H u) hS nV r lam0 dom hk I ψ e') : Nonempty (LocalClassData G X) := by
  subst hG
  exact ⟨{
    cls := fun a L => e (Cmp.clsR hk I (isUnit_det_gram0 D.sp) a L)
    cls_iff := fun a a' L L' hL hL' =>
      e.injective.eq_iff.trans (Cmp.clsR_iff hS r lam0 dom hk I ψ e' (isUnit_det_gram0 D.sp) hH a a' L L' hL hL')
    cls_surj := fun x => by
      obtain ⟨a, L, hL, hx⟩ := Cmp.clsR_surj hS r lam0 dom hk I ψ e' (isUnit_det_gram0 D.sp) hH (e.symm x)
      exact ⟨a, L, hL, by rw [hx, Equiv.apply_symm_apply]⟩
    stab_zero := fun a L hL =>
      (Cmp.stab_card hS r lam0 dom hk I ψ e' (isUnit_det_gram0 D.sp) hH a L hL).trans
        (Triv.card_stab (H u) D.host.g_prime D.host.g_ne _) }⟩
end Formalism.L2.G.TwTie0
