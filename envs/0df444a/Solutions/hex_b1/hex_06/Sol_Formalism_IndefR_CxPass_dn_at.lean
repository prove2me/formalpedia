-- Prove2me | solution 1 for Formalism.IndefR.CxPass.dn_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:24:08.098513+00:00
-- url     : https://prove2.me/submissions/607290a3-c1a6-4d4d-b8ac-bba86cf94081

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_a6.hex_96.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_ratLev
import Theorems.hex_e8.hex_50.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_dn
import Theorems.hex_69.hex_0a.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_type
import Theorems.hex_1a.hex_dd.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_range_le
import Theorems.hex_a0.hex_d0.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_goodAt_idem
import Theorems.hex_ef.hex_11.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_goodAt_type
import Theorems.hex_85.hex_25.Thm_Formalism_IndefR_CxPass_LevelOperators_goodAt_bot
import Theorems.hex_c0.hex_66.Thm_Formalism_IndefR_CxPass_LevelOperators_goodR_eq
import Theorems.hex_dc.hex_aa.Thm_Formalism_IndefR_CxPass_LevelOperators_range_toF
import Theorems.hex_5c.hex_01.Thm_Formalism_IndefR_CxPass_good_part_complex_eq_range
import Theorems.hex_44.hex_c4.Thm_Formalism_IndefR_Cx_CxData_iC_eq_comp
import Theorems.hex_93.hex_19.Thm_Formalism_IndefR_Cx_CxData_lin_uQ_cpt
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m} {X : CxData A.fam.amb}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)} {Zsc : DefSub A.fam.amb → IndefScale A.fam.base}
open LevelOperators
namespace Formalism.IndefR.CxPass
theorem _root_.solution {s : ℕ} (hok : A.fam.Ok s) {gE : Representation ℂ G X.EE}
    (Hs : ∀ t, Hyp A.fam.base.v0.embedding (X.jR t) (A.fam.R t).r (fun g => X.opC t (Sum.inr g)) gE (X.Θ t))
    (hRZ : X.RatZ) (hG2 : PrincipalInjectiveCommonRange A X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc))
    {cv : CrdV A.fam.amb} {b : Bool} (P : Subgroup G) (ψ : P →* Kˣ)
    (hv : ∀ t, cv.v0R X.zs b t = BlockGood.goodR (A.fam.R t) (A.fam.lvl P ψ))
    (hE : X.EEl b = EEg A X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) ⊓ typeSp A X gE P ψ) :
    X.DnLev cv b := by
  intro t
  rintro _ ⟨u, hu, rfl⟩
  have hu0 : u ∈ Submodule.span ℂ (X.jR t '' (BlockGood.goodR (A.fam.R t) (A.fam.lvl P ψ) : Set _)) := by
    have := hu
    unfold CxData.V0C at this
    rwa [hv t] at this
  rw [good_part_complex_eq_range (Hs t) (hv t)] at hu
  rw [hE]
  refine ⟨?_, ?_⟩
  · have hle : LinearMap.range (opV A.fam.base.v0.embedding (fun g => X.opC t (Sum.inr g))
          (goodAt (A.fam.lvl P ψ).X (A.fam.lvl P ψ).P (A.fam.lvl P ψ).ψ)) ≤
        LinearMap.range (opV A.fam.base.v0.embedding (fun g => X.opC t (Sum.inr g))
          (goodAt (A.fam.lvl ⊥ 1).X (A.fam.lvl ⊥ 1).P (A.fam.lvl ⊥ 1).ψ)) := by
      have e1 : goodAt (A.fam.lvl ⊥ 1).X (A.fam.lvl ⊥ 1).P (A.fam.lvl ⊥ 1).ψ = idemOf A.fam.X := goodAt_bot A.fam.X _
      rw [e1]
      exact (Hs t).range_le A.fam.X P ψ
    obtain ⟨u', hu', hΘ⟩ := (Hs t).dn _ (opF_goodAt_idem _ (A.fam.lvl ⊥ 1).X hok.irr _ _) (hle hu)
    rw [← (Hs t).ratLev (hRZ.1 t) _ (opF_goodAt_idem _ (A.fam.lvl ⊥ 1).X hok.irr _ _)] at hu'
    have hZeq : ((LinearMap.range (LinearMap.adjoint (X.Θ t))).comap (X.jR t) ⊓
          LinearMap.range (opF (A.fam.R t).r (goodAt (A.fam.lvl ⊥ 1).X (A.fam.lvl ⊥ 1).P (A.fam.lvl ⊥ 1).ψ))) =
        LinearMap.range ((A.fam.R t).toF (A.fam.lvl ⊥ 1) (X.Z t)) := by
      rw [range_toF, goodR_eq]
      rfl
    rw [hZeq] at hu'
    have h2 : Submodule.span ℂ (X.jR t '' (LinearMap.range ((A.fam.R t).toF (A.fam.lvl ⊥ 1) (X.Z t)) : Set _)) ≤
        LinearMap.range (lin (X.uQ (crdOf A ⊥ 1 P1 ψ1 Dc Sp Zsc) false t)) := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨cpt A.fam.base.v0.embedding x, X.lin_uQ_cpt (crdOf A ⊥ 1 P1 ψ1 Dc Sp Zsc) false t x⟩
    obtain ⟨c, hc⟩ := h2 hu'
    show X.Θ t u ∈ LinearMap.range (X.iC (crdOf A ⊥ 1 P1 ψ1 Dc Sp Zsc) false A.fam.base.μ0)
    rw [← (hG2.2 t).2, ← hΘ, ← hc, ← X.iC_eq_comp]
    exact ⟨c, rfl⟩
  · show X.Θ t u ∈ typeSp A X gE P ψ
    unfold typeSp
    rw [Submodule.mem_iInf]
    intro h
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    refine (Hs t).type (h : G) ((ψ h : Kˣ) : K) _ (fun x hx => ?_) hu0
    rw [goodR_eq] at hx
    exact opF_goodAt_type _ _ hok.irr P ψ h x hx
end Formalism.IndefR.CxPass
