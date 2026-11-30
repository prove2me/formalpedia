-- Prove2me | solution 1 for GlobalTheory.Member.AALev.mem_of_forall_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:18:56.289026+00:00
-- url     : https://prove2.me/submissions/ab93e232-dc38-4b62-b2c4-81ec91dab44c

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Theorems.hex_a6.hex_38.Thm_GlobalTheory_Member_AALev_one_tmul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.Member GlobalTheory.Member.AALev
open GlobalTheory.AdLat
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Member.AALev
theorem _root_.solution {A : FractionalIdeal (𝓞 E)⁰ E} (hA : A ≠ 0) (S : AddSubgroup (Fin n → RA F E))
    (u : Fin n → RA F E)
    (h : ∀ a' ∈ A⁻¹, ∀ a ∈ A, ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] a' : RA F E) •
      ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] a : RA F E) • u ∈ S) : u ∈ S := by
  have h1 : (1 : E) ∈ A⁻¹ * A := by
    rw [inv_mul_cancel₀ hA]; exact FractionalIdeal.one_mem_one _
  have h2 : ∀ c ∈ A⁻¹ * A, ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] c : RA F E) • u ∈ S := by
    intro c hc
    refine FractionalIdeal.mul_induction_on hc (fun a' ha' a ha => ?_) (fun x y hx hy => ?_)
    · rw [one_tmul_mul, ← smul_smul]; exact h a' ha' a ha
    · rw [TensorProduct.tmul_add, add_smul]; exact add_mem hx hy
  have h3 := h2 1 h1
  rwa [← Algebra.TensorProduct.one_def, one_smul] at h3
end GlobalTheory.Member.AALev
