-- Prove2me | solution 1 for RootFieldNumerics.Ref.val_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:52:35.894202+00:00
-- url     : https://prove2.me/submissions/5fd19e97-aa52-4d27-93d0-756c502f05ae

import Mathlib
import Definitions.hex_e0.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapComp
import Definitions.hex_09.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantEigenProjector
import Definitions.hex_15.hex_d0.Def_Development_WeilBound_CoreStatements_FlagImmersions_InvNatCastMem
import Theorems.hex_d1.hex_25.Thm_RootFieldNumerics_Ref_inv_natCast_mem
import Theorems.hex_5c.hex_12.Thm_RootFieldNumerics_Ref_inv_mem_of_ne
import Theorems.hex_c9.hex_3f.Thm_RootFieldNumerics_Ref_exists_split
import Theorems.hex_1c.hex_7e.Thm_RootFieldNumerics_Ref_unit_off
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_3d.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_core
import Theorems.hex_3c.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_core
import Theorems.hex_ab.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_charZero_of_hodgeCpt
import Theorems.hex_b2.hex_79.Thm_GlobalTheory_T_log_denominator_bound_primes
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace RootFieldNumerics.Ref
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H)
    (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F))
    (Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys)
    (R : Top.RootModel (CMType H) (D.p + D.q)) (o₀ : RootOrigin Y ∅ R Fx) :
    ∃ C₀ : ℝ, ∀ (S : Finset ℕ) (M : Top.RootModel (CMType H) (D.p + D.q)) (o : RootOrigin Y S M Fx)
      (i : R.Ω →+* M.Ω), i.comp o₀.g = o.g → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ S) →
      (∀ p ∈ S, ∃ κ, HT.IsCp p κ ∧ HT.Sandwich o.𝔐 p κ) →
      ∃ q m : ℕ, 0 < q ∧ 0 < m ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ∈ S) ∧
        Real.log m ≤ q * (C₀ + ∑ p ∈ S, (if p = 2 then 2 else 1 / ((p : ℝ) - 1)) * Real.log p) ∧
        ∀ (r : RootIx D) (cM : (k : M.K) → M.ι k) (cR : (k : R.K) → R.ι k) (W : ValuationSubring M.Ω),
          (∀ k, M.y ⟨k, cM k⟩ ≠ 0) → (∀ k, R.y ⟨k, cR k⟩ ≠ 0) → (∀ k j, M.y ⟨k, j⟩ / M.y ⟨k, cM k⟩ ∈ W) →
          (∀ k j, i (R.y ⟨k, j⟩ / R.y ⟨k, cR k⟩) ∈ W) →
          (m : M.Ω) * (i ((∏ k, R.y ⟨k, cR k⟩ ^ R.xdeg r k) * o₀.e r) /
            ((∏ k, M.y ⟨k, cM k⟩ ^ M.xdeg r k) * o.e r)) ^ q ∈ W ∧
          (m : M.Ω) * (((∏ k, M.y ⟨k, cM k⟩ ^ M.xdeg r k) * o.e r) /
            i ((∏ k, R.y ⟨k, cR k⟩ ^ R.xdeg r k) * o₀.e r)) ^ q ∈ W := by
  obtain ⟨m₀, hm₀, hcore⟩ := OrVert.core E H D l Xo c Y Sys Fx R o₀
  refine ⟨Real.log m₀, ?_⟩
  intro S M o i hi hdisc hS
  haveI : CharZero M.Ω := Sandwich.charZero_of_hodgeCpt o.𝔐
  obtain ⟨q, m, hq, hm, hlog, hnum⟩ := GlobalTheory.T.log_denominator_bound_primes S m₀ o.𝔐.S_prime hm₀
  obtain ⟨a, b, e, ha, hb⟩ := exists_split S m hm
  have ha0 : 0 < a := Nat.pos_of_mul_pos_right (e ▸ hm)
  have hb0 : 0 < b := Nat.pos_of_mul_pos_left (e ▸ hm)
  have ham : a ≤ m := e ▸ Nat.le_mul_of_pos_right a hb0
  refine ⟨q, a, hq, ha0, ha, le_trans (Real.log_le_log (by exact_mod_cast ha0) (by exact_mod_cast ham)) hlog, ?_⟩
  intro r cM cR W h1 h2 h3 h4
  by_cases hW : ∀ p ∈ S, (p : M.Ω)⁻¹ ∈ W
  · obtain ⟨u1, u2⟩ := unit_off E H D l Xo c Y Sys Fx R o₀ S M o i hi hdisc r cM cR W h1 h2 h3 h4 hW
    exact ⟨mul_mem (natCast_mem W a) (pow_mem u1 q), mul_mem (natCast_mem W a) (pow_mem u2 q)⟩
  · push Not at hW
    obtain ⟨p, hp, hpW⟩ := hW
    have hbW : (b : M.Ω)⁻¹ ∈ W := inv_natCast_mem W b fun p' hp' hd =>
      inv_mem_of_ne W (o.𝔐.S_prime p hp) hp' (fun h => hb p' hp' hd (h ▸ hp)) hpW
    have hb' : (b : M.Ω) ≠ 0 := Nat.cast_ne_zero.2 hb0.ne'
    have conv : ∀ x : M.Ω, (m : M.Ω) * x ∈ W → (a : M.Ω) * x ∈ W := fun x hx => by
      have e' : (a : M.Ω) * x = (b : M.Ω)⁻¹ * ((m : M.Ω) * x) := by
        rw [e]; push_cast; field_simp
      rw [e']
      exact mul_mem hbW hx
    obtain ⟨κ, hκ, a1, a2⟩ := hcore S M o i hi hS r cM cR W h1 h2 h3 h4
    exact ⟨conv _ (hnum M.Ω W κ hκ _ a1), conv _ (hnum M.Ω W κ hκ _ a2)⟩
end RootFieldNumerics.Ref
