-- Prove2me | solution 1 for Formalism.L2.Col.mhl_decoRaw_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:37:46.595357+00:00
-- url     : https://prove2.me/submissions/e336b5b4-2dc0-431a-ba03-20f0d36734c6

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_b0.hex_3e.Thm_Formalism_L2_Col_rll_put_ne
import Theorems.hex_a9.hex_f0.Thm_Formalism_L2_Col_rll_put_self
import Theorems.hex_ae.hex_41.Thm_Formalism_L2_Col_updn_be_loc
import Theorems.hex_c3.hex_3d.Thm_Formalism_L2_Col_updn_f_loc
import Theorems.hex_2b.hex_e6.Thm_Formalism_L2_Col_updn_mem_loc
import Theorems.hex_00.hex_ce.Thm_Formalism_L2_DIV_eq_of_forall_localized_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (ST SG : Finset (Pl E)) (hST : ∀ Q ∈ ST, ¬ IsOver v Q) (hSG : ∀ Q ∈ SG, ¬ IsOver v Q)
    (X : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) {k' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)}
    (hk' : k' ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) :
    decoRaw ST SG (X * rll_put n v (bc (prV (E := E) v) k'⁻¹)) = decoRaw ST SG X := by
  have hv : bc (prV (E := E) v) (X * rll_put n v (bc (prV (E := E) v) k'⁻¹)) = bc (prV (E := E) v) (X * k'⁻¹) := by
    rw [map_mul, rll_put_self, ← map_mul]
  have hoff : ∀ Q : Pl E, ¬ IsOver v Q →
      bc (prV (E := E) (Formalism.L2.DIV.underPl F Q)) (X * rll_put n v (bc (prV (E := E) v) k'⁻¹)) =
        bc (prV (E := E) (Formalism.L2.DIV.underPl F Q)) X := by
    intro Q hQ
    have hne : Formalism.L2.DIV.underPl F Q ≠ v := by
      rintro rfl
      exact hQ rfl
    rw [map_mul, rll_put_ne n v _ hne, mul_one]
  ext1
  · refine Formalism.L2.DIV.eq_of_forall_localized_eq fun Q => ?_
    by_cases hQ : IsOver v Q
    · exact (updn_mem_loc hQ hv).trans (by rw [globLat_mul_St n X hk']; rfl)
    · exact updn_mem_loc (v := Formalism.L2.DIV.underPl F Q) rfl (hoff Q hQ)
  · funext Q
    exact updn_f_loc ST SG (v := Formalism.L2.DIV.underPl F Q.1) Q rfl (hoff Q.1 (hST Q.1 Q.2))
  · funext w
    exact updn_be_loc ST SG (v := Formalism.L2.DIV.underPl F w.1) w rfl (hoff w.1 (hSG w.1 w.2))
end Formalism.L2.Col
