-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.Gen1.cint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:30:27.354496+00:00
-- url     : https://prove2.me/submissions/ce622cb0-e766-4a2c-bc47-327c23d1c848

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_c8.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_IntDown
import Theorems.hex_e6.hex_8b.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_int
import Theorems.hex_11.hex_9a.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_im_ne
import Theorems.hex_88.hex_60.Thm_UpperTheory_V_Z_Sym_Loc_PS_sc_mem
import Theorems.hex_01.hex_b5.Thm_UpperTheory_V_Z_Sym_Loc_algebraMap_etau
import Theorems.hex_83.hex_77.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PK
namespace Gen1
theorem _root_.solution (L : IsLoc O Δ) {x : Etau K τ} (h : Gen1 O x) {c : (Etau K τ)ˣ} (hc : c ∈ Cint O τ) :
    ∃ (s : Kˣ) (u : (Etau K τ)ˣ), IsIntegral O (u : Etau K τ) ∧ IsIntegral O ((u⁻¹ : (Etau K τ)ˣ) : Etau K τ) ∧ c = PS.sc τ s * u := by
  haveI := L.frac
  have h0 := h.im_ne
  have key : ∀ (s : K) (a b : O), (IsUnit a ∨ IsUnit b) → (c : Etau K τ) = algebraMap K _ s * (algebraMap O _ a + algebraMap O _ b * x) →
      ∃ (s : Kˣ) (u : (Etau K τ)ˣ), IsIntegral O (u : Etau K τ) ∧ IsIntegral O ((u⁻¹ : (Etau K τ)ˣ) : Etau K τ) ∧ c = PS.sc τ s * u := by
    intro s a b hab e
    have hs : s ≠ 0 := fun h => c.ne_zero (by rw [e, h]; simp)
    let u : (Etau K τ)ˣ := (PS.sc τ (Units.mk0 s hs))⁻¹ * c
    have hu : (u : Etau K τ) = algebraMap O _ a + algebraMap O _ b * x := by
      rw [Units.val_mul, e]; exact Units.inv_mul_cancel_left (PS.sc τ (Units.mk0 s hs)) _
    have huc : u ∈ Cint O τ := mul_mem (inv_mem (PS.sc_mem _)) hc
    have h1 : IsIntegral O (((u⁻¹ : (Etau K τ)ˣ) : Etau K τ) * star (u : Etau K τ)) := by simpa [quo] using huc.2
    obtain ⟨d, hd⟩ := h.disc
    have hxx : (x - star x) ^ 2 = algebraMap O _ (d : O) := by
      rw [algebraMap_etau (O := O), hd]; ext <;> simp [sq] <;> ring
    have hsu : star (u : Etau K τ) = algebraMap O _ a + algebraMap O _ b * star x := by
      rw [hu, algebraMap_etau a, algebraMap_etau b]; ext <;> simp <;> ring
    have hui := u.inv_mul
    set i := ((u⁻¹ : (Etau K τ)ˣ) : Etau K τ)
    have hdi : algebraMap O (Etau K τ) (d : O) * algebraMap O _ ((d⁻¹ : Oˣ) : O) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have h2 : IsIntegral O (i * algebraMap O _ b) := by
      convert ((isIntegral_one.sub h1).mul (h.int.sub (isIntegral_star h.int))).mul (isIntegral_algebraMap (x := ((d⁻¹ : Oˣ) : O))) using 1
      rw [hsu]; rw [hu] at hui
      linear_combination (-(i * algebraMap O _ b)) * hdi - (i * algebraMap O _ b * algebraMap O _ ((d⁻¹ : Oˣ) : O)) * hxx +
        ((x - star x) * algebraMap O _ ((d⁻¹ : Oˣ) : O)) * hui
    have h3 : IsIntegral O (i * algebraMap O _ a) := by
      convert isIntegral_one.sub (h2.mul h.int) using 1
      rw [hu] at hui
      linear_combination hui
    have h4 : ∀ e : O, IsUnit e → IsIntegral O (i * algebraMap O _ e) → IsIntegral O i := fun e he hi => by
      obtain ⟨f, hf⟩ := he.exists_right_inv
      have := hi.mul (isIntegral_algebraMap (x := f))
      rwa [mul_assoc, ← map_mul, hf, map_one, mul_one] at this
    exact ⟨Units.mk0 s hs, u, hu ▸ isIntegral_algebraMap.add (isIntegral_algebraMap.mul h.int), hab.elim (h4 a · h3) (h4 b · h2), by simp [u]⟩
  obtain ⟨α, β, e⟩ : ∃ α β : K, (c : Etau K τ) = algebraMap K _ α + algebraMap K _ β * x :=
    ⟨(c : Etau K τ).re - (c : Etau K τ).im / x.im * x.re, (c : Etau K τ).im / x.im, by ext <;> simp; field_simp⟩
  by_cases hβ : β = 0
  · exact key α 1 0 (.inl isUnit_one) (by simp [e, hβ])
  rcases ValuationRing.isInteger_or_isInteger O (α / β) with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine key β r 1 (.inr isUnit_one) ?_
    rw [e, algebraMap_etau (O := O), hr, map_one, one_mul, mul_add, ← map_mul, mul_div_cancel₀ _ hβ]
  · by_cases hα : α = 0
    · exact key β 0 1 (.inr isUnit_one) (by simp [e, hα])
    refine key α 1 r (.inl isUnit_one) ?_
    rw [e, algebraMap_etau r, hr, map_one, mul_add, mul_one, ← mul_assoc, ← map_mul, inv_div, mul_div_cancel₀ _ hα]
end Gen1
end UpperTheory.V.Z.Sym.Loc.PK
