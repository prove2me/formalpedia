-- Prove2me | solution 1 for UpperTheory.V.Ws.Po.compP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:12:18.877824+00:00
-- url     : https://prove2.me/submissions/244d76f5-91ab-42ad-8875-b6c90a66cb5e

import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_5b.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompSelf
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompMap
import Definitions.hex_f9.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartL
import Definitions.hex_e3.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartP
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CompKer
import Definitions.hex_c1.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PhiCond
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
import Definitions.hex_a6.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivCond
import Definitions.hex_c6.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_ClosedOfSet
import Theorems.hex_fe.hex_e5.Thm_UpperTheory_V_Ws_Po_frac_alg
import Theorems.hex_e2.hex_f3.Thm_UpperTheory_V_Ws_Po_rep_ex
import Theorems.hex_c9.hex_ec.Thm_UpperTheory_V_Ws_Po_closedP
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_GradeZeroInterpolatingElement_facts
import Theorems.hex_94.hex_a4.Thm_UpperTheory_V_GradeZeroInterpolatingElement_ptMap
import Theorems.hex_e7.hex_01.Thm_UpperTheory_V_GradeZeroInterpolatingElement_r0pt
import Theorems.hex_69.hex_78.Thm_UpperTheory_V_Loc_compKer
import Theorems.hex_3d.hex_fb.Thm_UpperTheory_V_Loc_spChartP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Po
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [hl : Fact l.Prime] {c : Coef l} (D : Raw Ω c)
namespace UpperTheory.V.Ws.Po
theorem _root_.solution (hD : D.Good) (hP : Loc.LocalPublishedTheorems) (p : ℕ) (hp : p ∈ D.Sb) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra c.O U) (_ : IsCO c.O U) (ρ : Lift c.O (D.rbarAt p) U) (J : Ideal U),
      Represents (D.condP p) ρ ∧ ∀ (C : Type) [CommRing C] [Algebra c.O C] [IsCO c.O C] (f : U →ₐ[c.O] C),
        OnComp (D.condP p) (D.r0At p) (ρ.map f) ↔ J ≤ RingHom.ker f := by
  obtain ⟨ρ₀, -, hpt⟩ := r0pt D hD
  obtain ⟨R, _, _, _, ρ, hrep⟩ := rep_ex D hD hP p ((facts D hD).1 p hp).1 _ (closedP D p) _
    (((ptMap D hD c.O ρ₀).1 hpt).atP p hp)
  obtain ⟨_, _, _⟩ := frac_alg l c.O
  obtain ⟨x, P, w, φ, hx, hφ, hy, -, -⟩ := Loc.spChartP D hD p hp (FractionRing c.O) R ρ hrep
  refine ⟨R, inferInstance, inferInstance, inferInstance, ρ, P, hrep, fun C _ _ _ f => ?_⟩
  rw [← hx]
  exact Loc.compKer (l := l) (FractionRing c.O) _ _ R ρ hrep x P φ hφ hy C f
end UpperTheory.V.Ws.Po
