-- Prove2me | solution 1 for Formalism.L2.DIV.nd_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:57.452158+00:00
-- url     : https://prove2.me/submissions/818290af-db28-4c97-b731-ac4d0469b671

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_91.hex_c4.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NabDual
import Theorems.hex_a0.hex_8d.Thm_Formalism_L2_DIV_nd_map_star_star
import Theorems.hex_99.hex_84.Thm_Formalism_L2_DIV_nd_mem_dual
import Theorems.hex_b1.hex_b7.Thm_Formalism_L2_DIV_baseChangeSpace_holds
import Theorems.hex_84.hex_73.Thm_Formalism_L2_DIV_du_hdualFr_eq
import Theorems.hex_a3.hex_29.Thm_Formalism_L2_DIV_pairK_apply
import Theorems.hex_b5.hex_f1.Thm_Formalism_L2_DIV_pairP_eq_pairB
import Theorems.hex_02.hex_01.Thm_Formalism_L2_DIV_pairingBSymm_holds
import Theorems.hex_77.hex_4b.Thm_Formalism_L2_DIV_polyAction_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_DIV_transLat_gLat
import Theorems.hex_b9.hex_d6.Thm_P2M_Formalism_L2_DIV_polyAction_one__f4d3cf3e4198


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (lam : ι → DomWeight n) (T T' : Submodule (𝓞 K) (Pol K ι n))
    (G : ι → GL (Fin n) K) (M : ι → Submodule (𝓞 K) (Fin n → K))
    (hdesc : ∀ F : Pol K ι n, F ∈ transLat lam T M ↔
      MvPolynomial.map (starRingEnd K) F ∈ transLat lam T (fun τ => bcLat (starRingEnd K) (M τ)))
    (hdual : ∀ x : Pol K ι n, x ∈ VV K lam →
      (x ∈ transLat lam T' (fun τ => dualFr (bcLat (starRingEnd K) (M τ))) ↔
        ∀ y ∈ transLat lam T (fun τ => bcLat (starRingEnd K) (M τ)), y ∈ VV K lam →
          pairB lam x y ∈ (1 : Submodule (𝓞 K) K)))
    (x : VV K lam) :
    x ∈ Formalism.HermitianLatticesTheory.dual (pairK lam fun τ => ((G τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
        ((transLat lam T M).comap ((VV K lam).subtype.restrictScalars (𝓞 K))) ↔
      (x : Pol K ι n) ∈ transLat lam T' (fun τ => hdualFr ((G τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (M τ)) := by
  have hsp := (baseChangeSpace_holds K K (starRingEnd K) ι n lam).1
  have e1 : (fun τ => hdualFr ((G τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (M τ)) =
      fun τ => gLat (G⁻¹ τ) (dualFr (bcLat (starRingEnd K) (M τ))) := funext fun τ => du_hdualFr_eq (G τ) (M τ)
  rw [nd_mem_dual, e1, transLat_gLat]
  have e2 : (x : Pol K ι n) ∈ (transLat lam T' fun τ => dualFr (bcLat (starRingEnd K) (M τ))).map
      ((actP lam G⁻¹).restrictScalars (𝓞 K)) ↔
      actP lam G (x : Pol K ι n) ∈ transLat lam T' fun τ => dualFr (bcLat (starRingEnd K) (M τ)) := by
    constructor
    · rintro ⟨z, hz, hzx⟩
      rw [← hzx, LinearMap.coe_restrictScalars, ← polyAction_mul, mul_inv_cancel, polyAction_one₂]
      exact hz
    · intro h
      refine ⟨_, h, ?_⟩
      rw [LinearMap.coe_restrictScalars, ← polyAction_mul, inv_mul_cancel, polyAction_one₂]
  rw [e2, hdual _ (polyAction_mem_VV lam G x.2)]
  constructor
  · intro h y hy hyV
    have hy' : MvPolynomial.map (starRingEnd K) y ∈ transLat lam T M := by
      rw [hdesc, nd_map_star_star]; exact hy
    have hyV' : MvPolynomial.map (starRingEnd K) y ∈ VV K lam := (hsp y).1 hyV
    have := h ⟨_, hyV'⟩ hy'
    rw [pairK_apply, pairP_eq_pairB, nd_map_star_star] at this
    rwa [pairingBSymm_holds]
  · intro h y hy
    rw [pairK_apply, pairP_eq_pairB, pairingBSymm_holds]
    exact h _ ((hdesc _).1 hy) ((hsp _).1 y.2)
end Formalism.L2.DIV
