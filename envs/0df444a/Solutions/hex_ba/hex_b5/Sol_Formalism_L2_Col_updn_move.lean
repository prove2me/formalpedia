-- Prove2me | solution 1 for Formalism.L2.Col.updn_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:46:21.118279+00:00
-- url     : https://prove2.me/submissions/6c29ff0c-1a63-4062-9088-542049fa0cb9

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Theorems.hex_11.hex_89.Thm_Formalism_L2_Col_updn_decoRaw_eq
import Theorems.hex_b0.hex_9b.Thm_Formalism_L2_Col_Deco_SameOff_dia
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_bf.Thm_Formalism_L2_Col_decoOf_ptOf
import Theorems.hex_6c.hex_6f.Thm_Formalism_L2_Col_rla_dia_smulH
import Theorems.hex_2c.hex_b6.Thm_Formalism_L2_Col_rlc_rel_of_orbit
import Theorems.hex_dc.hex_f7.Thm_Formalism_L2_Col_rll_put_mem_UAd
import Theorems.hex_b0.hex_3e.Thm_Formalism_L2_Col_rll_put_ne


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
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n ST SG) (c₀ : DiaG E ST) (v : HeightOneSpectrum (𝓞 F)) (d d₁ d' : DecoSet E n ST SG)
    (h : Deco.SameOff ST SG v d.1 d₁.1) (g₀ : UF E n × H) (hg₀ : g₀ • d' = d₁) :
    ∃ (γ : URat hc n) (η : UAd hc n) (κ : levU hc n ST SG H), ratHom hc n γ = g₀.1 ∧ levRed hc n ST SG H κ = g₀.2 ∧
      (∀ v', v' ≠ v → bc (prV (E := E) v') (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) ∧
      bc (iA F E) (γ : GL (Fin n) E) * (ptOfD hc n ST SG c₀ d' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        (ptOfD hc n ST SG c₀ d : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * η * κ := by
  set y := ptOfD hc n ST SG c₀ d with hy
  set x := ptOfD hc n ST SG c₀ d₁ with hx
  have hdy : decoOf ST SG (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d.dia c₀⁻¹ := decoOf_ptOf hc n ST SG hS _
  have hdx : decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d₁.dia c₀⁻¹ := decoOf_ptOf hc n ST SG hS _
  have hry : decoRaw ST SG (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d.1.dia c₀⁻¹ := by
    rw [← rlc_decoOf_val hc n ST SG y.2, hdy]; rfl
  have hrx : decoRaw ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d₁.1.dia c₀⁻¹ := by
    rw [← rlc_decoOf_val hc n ST SG x.2, hdx]; rfl
  let η : UAd hc n := ⟨rll_put n v (bc (prV (E := E) v) ((y⁻¹ * x : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))),
    rll_put_mem_UAd hc n v (afsplit_bc_mem hc.sig 1 v _ (y⁻¹ * x).2)⟩
  have key : decoOf ST SG ((y * η : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
      g₀ • decoOf ST SG (ptOfD hc n ST SG c₀ d' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
    have h1 : decoOf ST SG ((y * η : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d₁.dia c₀⁻¹ := by
      apply Subtype.ext
      rw [rlc_decoOf_val hc n ST SG (y * η).2]
      refine Eq.trans ?_ hrx
      exact updn_decoRaw_eq ST SG v _ _ (by rw [hry, hrx]; exact h.dia ST SG c₀⁻¹)
    rw [h1]
    unfold ptOfD
    rw [decoOf_ptOf hc n ST SG hS, ← hg₀]
    exact rla_dia_smulH n ST SG H c₀⁻¹ g₀ d'
  obtain ⟨γ, κ, hγ, hκ, e⟩ := rlc_rel_of_orbit hc n ST SG H g₀ key
  refine ⟨γ, η, κ, hγ, hκ, fun v' hv' => rll_put_ne n v v' hv' _, ?_⟩
  rw [← Subgroup.coe_mul, e, inv_mul_cancel_right]
end Formalism.L2.Col
