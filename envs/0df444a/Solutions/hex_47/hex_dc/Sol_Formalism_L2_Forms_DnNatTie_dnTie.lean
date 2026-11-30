-- Prove2me | solution 1 for Formalism.L2.Forms.DnNatTie.dnTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:32:09.265091+00:00
-- url     : https://prove2.me/submissions/a1fce27e-c2a0-4375-a996-a65165516c22

import Definitions.hex_9b.hex_10.Def_Formalism_LocalToGlobal_HermitianForms_PrkSmul
import Definitions.hex_f2.hex_b9.Def_Formalism_LocalToGlobal_HermitianForms_Transport
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
import Theorems.hex_87.hex_a7.Thm_Formalism_L2_Forms_AdFun_transport
import Theorems.hex_38.hex_4d.Thm_P2M_Formalism_L2_Forms_exists_isTr__9eed13463614


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {A : AtTTied u} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 4000000
namespace Formalism.L2.Forms
namespace DnNatTie
theorem _root_.solution {P : LvTied u A i hi} {K : ClsTied u i hi} {W : ValTied u A.eV i hi K} (h : DnNatTie P K W) :
    DnTie P K W := by
  intro v c g hg0
  obtain ⟨γ, η, κ, h1, h2, h3, h4, h5⟩ := h v c g hg0
  refine ⟨γ, η, κ, h1, h2, h3, h4, fun f hf => ?_⟩
  funext s
  obtain ⟨y', hy'⟩ := exists_isTr' (embT D) γ.1 (W.eY s)
  have hs : IsTr (atInf (embT D) γ.1.1) (W.eY (W.eY.symm y')) (W.eY s) := by
    rw [Equiv.apply_symm_apply]; exact hy'
  rw [h5 _ s _ hs]
  exact (AdFun_transport K.lev (embT D) f hf γ.1 γ.2 (K.y c * η) _ κ h2 _ _ hs).symm
end DnNatTie
end Formalism.L2.Forms
