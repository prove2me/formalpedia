-- Prove2me | solution 1 for Formalism.L2.Col.colLevSym_mid_lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:18:45.48925+00:00
-- url     : https://prove2.me/submissions/b0f5c29c-cda6-434f-8073-df9d1a14c393

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Theorems.hex_60.hex_5b.Thm_Formalism_L2_Col_insGL_map_eq_extMon
import Theorems.hex_c1.hex_ea.Thm_P2M_Formalism_L2_Col_lamJsym_eq_lamSym__1e3c81bb3e22
import Theorems.hex_c0.hex_d2.Thm_Formalism_L2_Col_colLevSym_mid_H
import Theorems.hex_f8.hex_f8.Thm_Formalism_L2_Col_colLevSym_mid_lam
import Theorems.hex_29.hex_f1.Thm_Formalism_L2_Col_r_eq_sym
import Theorems.hex_46.hex_2c.Thm_Formalism_L2_Col_t_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']
namespace Formalism.L2.Col
theorem _root_.solution {j : ℕ} (h0 : j ≠ 0) (h1 : j + 1 < R.m) (w : Pr.vGs) (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* k') (σ₀ : X.K →+* ℂ)
    (M : ↥(colLevSym Ch j w).H) :
    σ₀ (((colLevSym Ch j w).lam M : X.Kˣ) : X.K) =
      Formalism.L2.Forms.lamX (glmPsi e σ₀ (Ch.psi0 w)) (fun s => glmChi e σ₀ (extChi (fun s => Ch.chi s w) s)) (R.N j) R.k R.rS R.t
        (R.m - 1 - j) j (colK_le_N R j) ((M.1 : Matrix (Fin (R.N j)) (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)).map e) := by
  obtain ⟨x, hx⟩ := M
  have hM : insGL (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) (R.m - 1 - j) R.k (R.N j + (R.m - 1 - j)) (colK_le_N R j) rfl x ∈
      HJsym (𝓞 X.E ⧸ w.1.asIdeal) (R.N j + (R.m - 1 - j)) R.k R.r R.t j R.rS (r_le_Y (by omega)) := by
    rw [colLevSym_mid_H Ch h0 h1 w] at hx
    exact hx
  rw [colLevSym_mid_lam Ch h0 h1 w ⟨x, hx⟩ hM, lamJsym_eq_lamSym' e σ₀ _ _ (r_eq_sym R) (t_pos R) (by rw [← Y_eq_X_add (by omega)]) _ _]
  unfold Formalism.L2.Forms.lamX
  rw [insGL_map_eq_extMon]
end Formalism.L2.Col
