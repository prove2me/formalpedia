-- Prove2me | solution 2 for Formalism.L2.DIV.dual_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:49:25.059572+00:00
-- url     : https://prove2.me/submissions/bb889af7-53b2-4bf8-a5c2-7c23ff44a92d

import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Theorems.hex_83.hex_95.Thm_Formalism_L2_DIV_isUnit_det_gramK
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dd.hex_b3.Thm_Formalism_L2_DIV_gramHerm
import Theorems.hex_be.hex_13.Thm_Formalism_L2_DIV_nabDelDual
import Theorems.hex_30.hex_83.Thm_Formalism_L2_DIV_tauLatDual
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice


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
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n)
variable [StarRing K]
variable (cE : E →+* E) (hc : ∀ τ x, star (emb τ x) = emb τ (cE x)) (J : Matrix (Fin n) (Fin n) E)
  (hJ : Formalism.UG.IsHerm cE J) (hdet : IsUnit J.det) (L L' : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L)
  (hL' : ∀ y, y ∈ L' ↔ ∀ x ∈ L, Formalism.UG.hform cE J x y ∈ (algebraMap (𝓞 E) E).range)
include hc hJ hdet hL hL'
namespace Formalism.L2.DIV
theorem _root_.solution :
    Formalism.HermitianLatticesTheory.dual (pairV emb lam J) (nabAt emb lam L) = delAt emb lam L' ∧
    Formalism.HermitianLatticesTheory.dual (pairV emb lam J) (delAt emb lam L) = nabAt emb lam L' := by
  have h := nabDelDual K ι n lam (gramK emb J) (fun τ => tauLat emb τ L)
    (fun τ => (gramHerm E K ι n emb cE τ (hc τ) J hJ).1) (isUnit_det_gramK emb J hdet)
    (fun τ => tauLatLattice E K ι n emb τ L hL)
  have e : (fun τ => hdualFr (gramK emb J τ) (tauLat emb τ L)) = fun τ => tauLat emb τ L' :=
    funext fun τ => tauLatDual E K ι n emb cE τ (hc τ) J L L' hdet hL hL'
  rw [e] at h
  exact h
end Formalism.L2.DIV
