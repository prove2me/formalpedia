-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.act_mem_Dcr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:06.288305+00:00
-- url     : https://prove2.me/submissions/27d849eb-ce27-447b-a931-e94bf147413b

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_77.hex_f4.Thm_UpperTheory_V_Loc_Thick_mem_Dcr
import Theorems.hex_b1.hex_bc.Thm_UpperTheory_V_Loc_Thick_actC_mul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {G A V : Type} [Group G] [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] A V]
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution {K L : FinExt l} (h : K.1 ≤ L.1) (hn : ((GK L).subgroupOf (GK K)).Normal)
    (ρ : Representation A ↥(GK K) V) (γ : ↥(GK K)) {y : V ⊗[ℚ_[l]] Bcr l}
    (hy : y ∈ Dcr (GK L).subtype (ρ.comp (incl h) : Representation A ↥(GK L) V)) :
    actC (GK K).subtype ρ γ y ∈ Dcr (GK L).subtype (ρ.comp (incl h) : Representation A ↥(GK L) V) := by
  rw [mem_Dcr] at hy ⊢
  intro g
  have h1 := hy ⟨_, hn.conj_mem' (incl h g) g.2 γ⟩
  change actC (GK K).subtype ρ (γ⁻¹ * incl h g * γ) y = y at h1
  change actC (GK K).subtype ρ (incl h g) _ = _
  conv_rhs => rw [← h1, ← actC_mul]
  rw [← actC_mul, ← mul_assoc, mul_inv_cancel_left]
end UpperTheory.V.Loc.Thick
