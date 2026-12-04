-- Prove2me | solution 1 for Formalism.L2.Col.thk_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:12.97767+00:00
-- url     : https://prove2.me/submissions/b24f6273-c38d-4ca6-a2de-63334b5aca66

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_60.hex_eb.Thm_Formalism_L2_Col_rll_baseLb_eq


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} (SG : Finset (Pl E)) (H : Subgroup (GLG E n SG)) {π : 𝓞 E}
  (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {g : GL (Fin n) Rv} (hL : g ∈ stabGL (Formalism.L2.Herm.locL v (baseLb E n ST)))
    (hK : ∀ y ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)),
      (g : Matrix (Fin n) (Fin n) Rv) *ᵥ y - y ∈ Formalism.L2.Herm.locL v (rll_dLat n pE⁻¹)) :
    ∀ y ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)),
      ((g⁻¹ : GL (Fin n) Rv) : Matrix (Fin n) (Fin n) Rv) *ᵥ y - y ∈ Formalism.L2.Herm.locL v (rll_dLat n pE⁻¹) := by
  intro y hy
  have h1 := hK y hy
  rw [← rll_baseLb_eq n h] at h1 ⊢
  have h2 := ((Subgroup.inv_mem _ hL) _).1 h1
  have e : ((g⁻¹ : GL (Fin n) Rv) : Matrix (Fin n) (Fin n) Rv) *ᵥ ((g : Matrix (Fin n) (Fin n) Rv) *ᵥ y - y) =
      y - ((g⁻¹ : GL (Fin n) Rv) : Matrix (Fin n) (Fin n) Rv) *ᵥ y := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [e] at h2
  have := neg_mem h2
  rwa [neg_sub] at this
end Formalism.L2.Col
