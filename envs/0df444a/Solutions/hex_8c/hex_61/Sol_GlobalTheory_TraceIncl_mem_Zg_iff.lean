-- Prove2me | solution 1 for GlobalTheory.TraceIncl.mem_Zg_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:54:27.384508+00:00
-- url     : https://prove2.me/submissions/5979368a-2c83-4b74-bba3-3f7eec7b8349

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InjAndRatOfLi
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralEqSumOfSurjective
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueCharIsOfFinOrder
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlDetEqOneOfMemUnip
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKernelFiniteAdelicLawsStatement
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Theorems.hex_6c.hex_64.Thm_Formalism_IndefR_Arith_FormsL_mem_typeP
import Theorems.hex_a2.hex_4c.Thm_GlobalTheory_OnTies_OnTie_e_eOp
import Theorems.hex_9f.hex_79.Thm_GlobalTheory_OnTies_OnTie_rho_eq_of_actionPin
import Theorems.hex_61.hex_89.Thm_GlobalTheory_OnTies_toForms_bijective
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
open GlobalTheory GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
variable {T : Full D} [inst : Algebra T.J.Q.c.F D.what₂.LL] {R : RealDat D A T.J.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
  {h : LawsP T.toTop} {fw : FWTie T.J R κ v₀} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ}
  {ι : Fin D.R.m} {wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)} {nT : ℕ}
  {O : OnObj S P oc} {v : HeightOneSpectrum (𝓞 D.what₂.LL)} {i : Bs.J}
  {z : (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
    D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
  {act : P → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι) → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
  {inc : P →* G}
  {ℓ : G → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l)}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
  {y : (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A ι (R.mu v) U ψ) → D.what₂.LL)}
theorem solution (t : OnTie h fw hinj EX p ι wL wF nT O v i z act inc ℓ U ψ ph y) (ha : ActionPin h fw ι ℓ)
    (hU : U ≤ inc.range) (hχ : ∀ u ∈ U, (R.FW ι).chi u = 1) (x : Fin (O.nZ i) → D.what₂.LL) :
    x ∈ O.Zg i ↔ toForms h fw ι z x ∈ (R.FW ι).Wgood U ψ fun g => (idemOf A.X).coeff g := by
  have hb := toForms_bijective h fw ι z
  have key : ∀ (g : P) (hg : inc g ∈ U), O.ρ i g x = ((O.ψ g : 𝓞 D.what₂.LL) : D.what₂.LL) • x ↔
      (R.FW ι).ρ (inc g) (toForms h fw ι z x) =
        (((R.FW ι).chi (inc g) * ψ ⟨inc g, hg⟩ : D.what₂.LLˣ) : D.what₂.LL) • toForms h fw ι z x := fun g hg => by
    rw [← hb.1.eq_iff, t.rho_eq_of_actionPin ha, map_smul, t.ψ_eq g hg, hχ _ hg, one_mul]
  refine and_congr ?_ ?_
  · change x ∈ eig (O.ρ i) O.U O.ψ ↔ toForms h fw ι z x ∈ (R.FW ι).typeP U ψ
    simp only [eig, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, Arith.FormsL.mem_typeP]
    refine ⟨fun H u => ?_, fun H u => ?_⟩
    · obtain ⟨_, hu⟩ := u
      obtain ⟨g, rfl⟩ := hU hu
      exact (key g hu).1 (H ⟨g, t.U_eq.ge hu⟩)
    · exact (key u (t.U_eq.le u.2)).2 (H ⟨inc u, t.U_eq.le u.2⟩)
  · change x ∈ O.V₀ i ↔ toForms h fw ι z x ∈ LinearMap.range ((R.FW ι).eOp _)
    rw [t.V₀_eq]
    refine ⟨fun ⟨a, e⟩ => ⟨_, e ▸ (t.e_eOp a).symm⟩, fun ⟨b, e⟩ => ?_⟩
    obtain ⟨a, rfl⟩ := hb.2 b
    exact ⟨a, hb.1 ((t.e_eOp a).trans e)⟩
