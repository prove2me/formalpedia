-- Prove2me | solution 1 for Formalism.L2.Col.glc_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:25:28.909751+00:00
-- url     : https://prove2.me/submissions/0b1f9782-c2cd-40c9-be6e-e93b031e5b3b

import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
import Definitions.hex_b0.hex_50.Def_Formalism_LocalToGlobal_HermitianForms_DefsChi
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi
import Theorems.hex_0c.hex_e7.Thm_Formalism_L2_Col_glc_extChi
import Theorems.hex_ae.hex_21.Thm_Formalism_L2_Col_glc_charP
import Theorems.hex_f9.hex_5f.Thm_Formalism_L2_Col_glc_order
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_ec.hex_0a.Thm_Formalism_L2_Col_glmChi_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
open Formalism.L2.Forms (kv)
variable {X : Fields} {Pr : Primes X} {hc : Formalism.BasicNotions.CMData X.F X.E} (hPr : Pr.Ok) (S : GSplit (Pr := Pr) hc) {m : ℕ}
  (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ) (hCh : Ch.Ok)
namespace Formalism.L2.Col
theorem _root_.solution (i : Fin 2) : ∃ om : MulChar (ZMod (Pr.g i)) ℂ, orderOf om = Pr.g i - 1 ∧
    ∀ v h a (n : ℤ), a < m → (tieGLoc hPr S Ch σ₀ hCh).chiB i v h a (n : kv X.F v) = (om ^ (2 * (a + 1))) (n : ZMod (Pr.g i)) := by
  haveI : Fact (Pr.g i).Prime := ⟨hPr.g_prime i⟩
  obtain ⟨om₀, hinj, hom⟩ := hCh.chi_om i
  refine ⟨MulChar.ofUnitHom ((Units.map σ₀.toMonoidHom).comp om₀), glc_order σ₀ om₀ hinj, ?_⟩
  intro v h a n ha
  haveI := glc_charP hPr i (gwOf_mem hc hPr i v h)
  have hcast : (n : kv X.F v) = S.eK hPr i v h (n : kP (gwOf hc hPr i v h).1) := (map_intCast _ n).symm
  show glmChi (S.eK hPr i v h) σ₀ (extChi (fun s => Ch.chi s (gwOf hc hPr i v h)) a) (n : kv X.F v) = _
  by_cases hn : ((Pr.g i : ℕ) : ℤ) ∣ n
  · have h1 : (n : ZMod (Pr.g i)) = 0 := (CharP.intCast_eq_zero_iff _ (Pr.g i) n).2 hn
    have h2 : (n : kP (gwOf hc hPr i v h).1) = 0 := (CharP.intCast_eq_zero_iff _ (Pr.g i) n).2 hn
    rw [hcast, h1, h2, map_zero, MulChar.map_zero, MulChar.map_zero]
  · have h1 : (n : ZMod (Pr.g i)) ≠ 0 := fun h0 => hn ((CharP.intCast_eq_zero_iff _ (Pr.g i) n).1 h0)
    have h2 : (n : kP (gwOf hc hPr i v h).1) ≠ 0 := fun h0 => hn ((CharP.intCast_eq_zero_iff _ (Pr.g i) n).1 h0)
    have h3 : (n : kv X.F v) ≠ 0 := by
      rw [hcast]
      exact fun h0 => h2 ((map_eq_zero_iff _ (S.eK hPr i v h).injective).1 h0)
    let a' : (ZMod (Pr.g i))ˣ := Units.mk0 _ h1
    let x : (kP (gwOf hc hPr i v h).1)ˣ := Units.map (S.eK hPr i v h).symm.toRingHom.toMonoidHom (Units.mk0 _ h3)
    have hx : (x : kP (gwOf hc hPr i v h).1) = (n : kP (gwOf hc hPr i v h).1) := by
      show (S.eK hPr i v h).symm (n : kv X.F v) = _
      rw [hcast, RingEquiv.symm_apply_apply]
    have hval : (x : kP (gwOf hc hPr i v h).1) = (((a' : ZMod (Pr.g i)).val : ℕ) : kP (gwOf hc hPr i v h).1) := by
      rw [hx, ZMod.natCast_val]
      exact (map_intCast (ZMod.castHom (dvd_refl (Pr.g i)) (kP (gwOf hc hPr i v h).1)) n).symm
    have h4 := hom (gwOf hc hPr i v h) (gwOf_mem hc hPr i v h) ⟨a, ha⟩ a' x hval
    rw [hcast, ← hx, glmChi_apply, glc_extChi _ ha, h4]
    have h5 : (n : ZMod (Pr.g i)) = (a' : ZMod (Pr.g i)) := rfl
    rw [h5, MulChar.pow_apply_coe, MulChar.ofUnitHom_coe, Units.val_pow_eq_pow_val, map_pow]
    rfl
end Formalism.L2.Col
