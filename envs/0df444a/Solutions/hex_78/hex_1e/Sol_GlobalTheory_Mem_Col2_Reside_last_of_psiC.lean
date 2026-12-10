-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.last_of_psiC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T12:49:14.050739+00:00
-- url     : https://prove2.me/submissions/c533817c-454e-40b3-8bae-640e5d68425b

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_1e.hex_f5.Thm_GlobalTheory_Mem_Col2_Reside_sig_sig
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_8a.hex_0e.Thm_Formalism_L2_Col_rll_rho_eq_zero
import Theorems.hex_43.hex_fb.Thm_Formalism_L2_Col_rll_sigV_incl
import Theorems.hex_31.hex_2b.Thm_Formalism_L2_Col_rll_sigV_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
variable {M : Type} [AddCommGroup M] [Module (Formalism.BasicNotions.intV E v) M] (fT : baseDualV hc n ST v →ₗ[Formalism.BasicNotions.intV E v] M)
  (hL : ∀ x : baseDualV hc n ST v, x.1 ∈ latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseLb E n ST) → fT x = 0)
include hL
omit hL
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution {P : Pl E} (huniq : ∀ Q ∈ ST, IsOver v Q → Q = P) (x : baseDualV hc n ST v)
    (h0 : psiC hc n v h P x = 0) : x.1 (lastIdx n) ∈ 𝒪v := by
  obtain ⟨w, hw, e⟩ := rll_rho_eq_zero v h huniq _ h0
  have e1 := congrArg (sigR hc.sig (v.adicCompletion F)) e
  have e2 : sigR hc.sig (v.adicCompletion F) (sigR hc.sig (v.adicCompletion F) (ιv (star pE) * x.1 (lastIdx n))) =
      sigR hc.sig (v.adicCompletion F) (ιv pE * w) := e1
  rw [sig_sig, map_mul, rll_sigV_incl] at e2
  have e3 : x.1 (lastIdx n) = sigR hc.sig (v.adicCompletion F) w := by
    have e4 := congrArg (fun y => ιv (star pE)⁻¹ * y) e2
    beta_reduce at e4
    rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h.star_ne_zero, map_one, one_mul, one_mul] at e4
    exact e4
  rw [e3]
  exact rll_sigV_mem hc v hw
end GlobalTheory.Mem.Col2.Reside
