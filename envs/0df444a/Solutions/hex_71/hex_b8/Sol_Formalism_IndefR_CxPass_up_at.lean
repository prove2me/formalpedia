-- Prove2me | solution 1 for Formalism.IndefR.CxPass.up_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:06:13.239161+00:00
-- url     : https://prove2.me/submissions/49ce254e-989b-44a0-994d-667fc7ac06ce

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_1f.hex_8c.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_range_opV
import Theorems.hex_a9.hex_34.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_fixE
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_a0.hex_d0.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_goodAt_idem
import Theorems.hex_85.hex_25.Thm_Formalism_IndefR_CxPass_LevelOperators_goodAt_bot
import Theorems.hex_c0.hex_66.Thm_Formalism_IndefR_CxPass_LevelOperators_goodR_eq
import Theorems.hex_5c.hex_01.Thm_Formalism_IndefR_CxPass_good_part_complex_eq_range
import Theorems.hex_1b.hex_e9.Thm_Formalism_IndefR_Cx_BlockGood_toF_mem_goodR
import Theorems.hex_44.hex_c4.Thm_Formalism_IndefR_Cx_CxData_iC_eq_comp
import Theorems.hex_b3.hex_dd.Thm_Formalism_IndefR_Cx_CxData_lin_mem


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
    {cv : CrdV A.fam.amb} {b : Bool} (P : Subgroup G) (ψ : P →* Kˣ)
    (hv : ∀ t, cv.v0R X.zs b t = BlockGood.goodR (A.fam.R t) (A.fam.lvl P ψ))
    (hE : X.EEl b = EEg A X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) ⊓ typeSp A X gE P ψ) :
    X.UpLev cv b := by
  intro t
  rintro _ ⟨e, he, rfl⟩
  rw [hE] at he
  obtain ⟨⟨c, rfl⟩, hty⟩ := he
  rw [good_part_complex_eq_range (Hs t) (hv t)]
  refine (Hs t).up A.fam.X P ψ _ ?_ ?_
  · rw [X.iC_eq_comp]
    have hw : lin (X.uQ (crdOf A ⊥ 1 P1 ψ1 Dc Sp Zsc) false A.fam.base.μ0) c ∈
        LinearMap.range (opV A.fam.base.v0.embedding (fun g => X.opC A.fam.base.μ0 (Sum.inr g))
          (goodAt (A.fam.lvl ⊥ 1).X (A.fam.lvl ⊥ 1).P (A.fam.lvl ⊥ 1).ψ)) := by
      rw [(Hs A.fam.base.μ0).range_opV, ← goodR_eq]
      refine CxData.lin_mem (fun k => ?_) c
      exact Submodule.subset_span ⟨_, BlockGood.toF_mem_goodR (A.fam.R A.fam.base.μ0)
        (A.fam.lvl ⊥ 1) (X.zs.Z A.fam.base.μ0) _, rfl⟩
    have h3 := (Hs A.fam.base.μ0).fixE _ (opF_goodAt_idem _ (A.fam.lvl ⊥ 1).X hok.irr _ _) hw
    rwa [show goodAt (A.fam.lvl ⊥ 1).X (A.fam.lvl ⊥ 1).P (A.fam.lvl ⊥ 1).ψ = idemOf A.fam.X from
      goodAt_bot A.fam.X _] at h3
  · intro h
    have h3 := (Submodule.mem_iInf _).1 hty h
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h3
    exact h3
end Formalism.IndefR.CxPass
