-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRadRedS.phi_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:54:57.939053+00:00
-- url     : https://prove2.me/submissions/1d6be63a-10cd-4827-92fa-cae2394c87fe

import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Theorems.hex_30.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_wd
import Theorems.hex_66.hex_59.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_qr_of_dp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedS
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Classical
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.NFRadRedS
theorem _root_.solution (hπ : IsCRepOn (UWset k r z) π) (hπ' : IsCRepOn (UWset k r z') π')
    {φ : (Fin r → ℂ) × ℂ → (Wq →L[ℂ] Wp)} (hφ : ∀ q ∈ QR k r z z', φ q ∈ Fib k r z z' μsec π π' q.2)
    {c : Fin r → ℂ} {g : Q.Mx k r} (hx : (c, g) ∈ DomR k r z z') {a b : Q.Mx k r} (ha : a ∈ UWset k r z)
    (hb : b ∈ UWset k r z') (hg : g = a * muZ k r μsec (zetaL k r z z' (Fin.last r) g) * b) :
    Phi k r z z' μsec π π' φ c g = (π a).comp ((φ (c, zetaL k r z z' (Fin.last r) g)).comp (π' b)) := by
  have hq : (c, zetaL k r z z' (Fin.last r) g) ∈ QR k r z z' := qr_of_dp hx.1 hx.2.2
  have hex : ∃ p : Q.Mx k r × Q.Mx k r, p.1 ∈ UWset k r z ∧ p.2 ∈ UWset k r z' ∧
      g = p.1 * muZ k r μsec (zetaL k r z z' (Fin.last r) g) * p.2 := ⟨(a, b), ha, hb, hg⟩
  unfold Phi
  rw [dif_pos ⟨hx, hex⟩]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
  exact wd hπ hπ' (hφ _ hq) h1 ha h2 hb (h3.symm.trans hg)
end Formalism.FourierDecayAlt.P.NFRadRedS
