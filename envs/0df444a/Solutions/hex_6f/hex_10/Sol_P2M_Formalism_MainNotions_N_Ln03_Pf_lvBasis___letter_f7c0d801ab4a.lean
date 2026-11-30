-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___letter_f7c0d801ab4a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:52.971225+00:00
-- url     : https://prove2.me/submissions/0f97bcf5-58a3-40ad-8aae-9419f9f30759

import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
import Theorems.hex_1f.hex_3f.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___mul_d50c1f0ca939
import Theorems.hex_09.hex_16.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_mem_DcrisL
import Theorems.hex_11.hex_f6.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___Dcris_ea3c5c97d0be

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (ρ : Representation LL G V) {τ₀ τ₁ : K₀ →ₐ[Qp] LL}
    (h : τ₁.comp PD.σ = τ₀) {x : V ⊗[Qp] B} (hx : x ∈ DcrisL PD ρ τ₀) :
    φVB PD (LL := LL) (V := V) x ∈ DcrisL PD ρ τ₁ := by
  rw [lvBasis_mem_DcrisL] at hx ⊢
  refine ⟨lvBasis_φ_Dcris PD ρ hx.1, fun c => ?_⟩
  obtain ⟨c', rfl⟩ := PD.σ_bij.2 c
  rw [lvBasis_φ_mul, hx.2 c', map_smul, ← h, AlgHom.comp_apply]
end Formalism.MainNotions.N.Ln03.Pf
