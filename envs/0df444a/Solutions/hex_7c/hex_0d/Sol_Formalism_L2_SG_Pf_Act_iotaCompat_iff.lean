-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.iotaCompat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:20:11.53537+00:00
-- url     : https://prove2.me/submissions/5bc8e33c-5ca0-4e78-956d-789816e554c8

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_71.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActFrame
import Definitions.hex_a2.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Theorems.hex_46.hex_34.Thm_Formalism_L2_SG_Pf_Act_gmap_gSmul
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution {F : LFlag S r T} {F1 F2 : LFlag S r T'} (β : S.V ≃ₗ[E] S.V)
    (hβΛ : Formalism.HermitianLatticesTheory.gmap β Λ = Λ)
    (hN1 : XLam Λ F1 ≤ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F)
    (hN1' : XLam Λ F ≤ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F1)
    (hN2 : XLam Λ F2 ≤ Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F)
    (hβX : ∀ x ∈ XLam Λ F1, β x ∈ XLam Λ F2)
    (hrep : ∀ x' ∈ Lrep Λ F1, ∃ x ∈ Lrep Λ F, x' - x ∈ Ideal.span {(g : 𝓞 E)} • Λ)
    (hrep' : ∀ x ∈ Lrep Λ F, ∃ x' ∈ Lrep Λ F1, x - x' ∈ Ideal.span {(g : 𝓞 E)} • Λ) :
    IotaCompat Λ F F1 F2 β g ↔ ∀ x ∈ Lrep Λ F, β x - x ∈ NgX Λ g F F := by
  set N := Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F with hNdef
  have hgN : Ideal.span {(g : 𝓞 E)} • Λ ≤ N := le_sup_left
  have h1 : NgX Λ g F F1 = N := sup_eq_left.2 hN1
  have h2 : NgX Λ g F F2 = N := sup_eq_left.2 hN2
  have h0 : NgX Λ g F F = N := sup_eq_left.2 le_sup_right

  have hβN : ∀ y ∈ N, β y ∈ N := by
    intro y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 (hN1' hv)
    rw [map_add, map_add]
    refine N.add_mem (hgN (gmap_gSmul Λ g hβΛ hu)) (N.add_mem (hgN (gmap_gSmul Λ g hβΛ hw)) ?_)
    have := hN2 (hβX z hz)
    exact this
  unfold IotaCompat
  rw [h1, h2, h0]
  constructor
  · intro h x hx
    obtain ⟨x', hx', hxx'⟩ := hrep' x hx
    have e1 := (h x' hx' x hx).1 (hgN hxx')
    have e2 : β x - x = β (x - x') - (x - β x') := by rw [map_sub]; abel
    rw [e2]
    exact N.sub_mem (hβN _ (hgN hxx')) e1
  · intro h x' hx' l _
    obtain ⟨x, hx, hx'x⟩ := hrep x' hx'
    have hd : β x' - x' ∈ N := by
      have e : β x' - x' = β (x' - x) + (β x - x) - (x' - x) := by rw [map_sub]; abel
      rw [e]
      exact N.sub_mem (N.add_mem (hβN _ (hgN hx'x)) (h x hx)) (hgN hx'x)
    constructor
    · intro hl
      have e : l - β x' = (l - x') - (β x' - x') := by abel
      rw [e]
      exact N.sub_mem hl hd
    · intro hl
      have e : l - x' = (l - β x') + (β x' - x') := by abel
      rw [e]
      exact N.add_mem hl hd
end Formalism.L2.SG.Pf.Act
