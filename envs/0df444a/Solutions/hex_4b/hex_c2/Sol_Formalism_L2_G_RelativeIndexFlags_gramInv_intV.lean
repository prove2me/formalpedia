-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.gramInv_intV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:37:56.118481+00:00
-- url     : https://prove2.me/submissions/e9cedac7-1531-4dfe-ba77-b2f46eea1fd3

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Theorems.hex_ba.hex_a2.Thm_Formalism_L2_G_RelativeIndexFlags_entry_eq
import Theorems.hex_19.hex_13.Thm_Formalism_L2_G_RelativeIndexFlags_incl_mulVec
import Theorems.hex_a0.hex_d5.Thm_Formalism_L2_G_RelativeIndexFlags_mem_latS_latB
import Theorems.hex_a5.hex_a6.Thm_Formalism_L2_G_RelativeIndexFlags_pair_int
import Theorems.hex_83.hex_6b.Thm_Formalism_L2_G_RelativeIndexFlags_sig_int
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
  (φ : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
  (halg : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (B' : GL (Fin n) E) (hsd : SelfDualAt σ J v (latB B'))
    (hG : IsUnit (cT (σ : E →+* E) (B' : Matrix (Fin n) (Fin n) E) * J * (B' : Matrix (Fin n) (Fin n) E)).det) (a b : Fin n) :
    inclE (F := F) (v.adicCompletion F)
      ((cT (σ : E →+* E) (B' : Matrix (Fin n) (Fin n) E) * J * (B' : Matrix (Fin n) (Fin n) E))⁻¹ a b) ∈ intV E v := by
  set Gm := cT (σ : E →+* E) (B' : Matrix (Fin n) (Fin n) E) * J * (B' : Matrix (Fin n) (Fin n) E) with hGm
  have hdual : (B' : Matrix (Fin n) (Fin n) E) *ᵥ (Gm⁻¹ *ᵥ Pi.single b 1) ∈ dualSet (σ : E →+* E) J (latB B') := by
    intro x hx
    have hxB : x = (B' : Matrix (Fin n) (Fin n) E) *ᵥ (((B'⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    rw [hxB, Formalism.UG.P.hform_mulVec, ← hGm, Formalism.UG.P.hform_eq_dot, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG,
      Matrix.one_mulVec, dotProduct_single, mul_one]
    obtain ⟨c, hc⟩ := hx b
    show σ ((((B'⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ x) b) ∈ _
    rw [← hc]
    exact sig_int σ c
  have hmem := (hsd _).2 fun z hz => pair_int v σ J (latB B') _ hdual z hz
  have h1 := (mem_latS_latB v B' _).1 hmem a
  rw [← map_inv] at h1
  have e := incl_mulVec v ((B'⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
    ((B' : Matrix (Fin n) (Fin n) E) *ᵥ (Gm⁻¹ *ᵥ Pi.single b 1))
  have e' : ((bc (inclE (F := F) (v.adicCompletion F)) B'⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) :
      Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ (fun i => inclE (F := F) (v.adicCompletion F)
        (((B' : Matrix (Fin n) (Fin n) E) *ᵥ (Gm⁻¹ *ᵥ Pi.single b 1)) i)) = _ := e
  rw [e'] at h1
  rw [entry_eq Gm⁻¹ a b]
  have e2 : ((B'⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ ((B' : Matrix (Fin n) (Fin n) E) *ᵥ (Gm⁻¹ *ᵥ Pi.single b 1)) =
      Gm⁻¹ *ᵥ Pi.single b 1 := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [e2] at h1
  exact h1
end Formalism.L2.G.RelativeIndexFlags
