-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.exists_tiedObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:29:55.178558+00:00
-- url     : https://prove2.me/submissions/e51aaf25-addd-4278-922b-8536bcf38607

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_d6.hex_fe.Thm_Formalism_L2_Indef_Tree_exists_place3
import Theorems.hex_ed.hex_38.Thm_GlobalTheory_OnTies_exists_onTie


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
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
open Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.OnTies GlobalTheory.FormTies
open scoped TensorProduct
variable {J : CoreJ D} [inst : Algebra J.Q.c.F D.what₂.LL] {R : RealDat D A J.Q.c.F} {F : Face D A}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
attribute [local instance] GlobalTheory.RealIndexBound.runAlg
variable {fw : FWTie J R κ v₀} {hc : LawsCore J.toCore} {run : HeightOneSpectrum (𝓞 D.what₂.LL) → RunData J}
  {h : ∀ v, LawsP (run v).full.toTop} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D}
  {p : HeightOneSpectrum (𝓞 D.what₂.LL) → ℕ}
  {wL wF : HeightOneSpectrum (𝓞 D.what₂.LL) → ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {nT : ℕ}
  {ℓ : ∀ i : Fin D.R.m, G → (LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l ≃ₗ[𝓞 D.host.E] LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l)}
  {ph : Fin D.R.m → ℂ} {c : OnConst} {s : ℕ}
namespace GlobalTheory.RealIndexBound
theorem _root_.solution {P : Type} [Group P] [Finite P] (inc : P →* G) (O : OnObj ((R.toCx F).data F.cr false) P c)
    (ha : ∀ v (i : Fin D.R.m), ActionPin (T := (run v).full) (R := R) (h v) fw i (ℓ i))
    (ρ : ∀ i : Fin D.R.m, Representation (recB hc).KO P ((recB hc).Cusp ((i : ℕ) + 1) (κ i)))
    (hρ : ∀ v (i : Fin D.R.m), IsLevAct (run v).full.toTop (h v) ((i : ℕ) + 1) (κ i) (fun g => ℓ i (inc g)) fun g f => ρ i g f) :
    ∃ O' : OnObj ((R.toCx F).data F.cr false) P c, OnObjLevelCompatibility F fw hc run h hinj EX p wL wF nT ℓ ph inc O' := by
  obtain ⟨v₁, -⟩ := exists_place3 D.what₂.LL
  obtain ⟨O₁, z, y, -, H⟩ := exists_onTie (T := (run v₁).full) (R := R) (h v₁) fw hinj EX O (fun i => i) p (wL v₁) (wF v₁) nT
    inc ℓ ρ (hρ v₁) F.P0 F.ψ0⁻¹ ph
  let O' : OnObj ((R.toCx F).data F.cr false) P c :=
    { O₁ with
      Th := fun v i => scaledSpan (recPJ (h v) ((i : ℕ) + 1) (inR_succ i)) hinj EX (p v) (κ i) (wL v i) (wF v i) nT (z i)
      σ := fun v i => runScalar (recB (h v).toLawsCore) hinj EX (κ i) (wL v i) (wF v i) nT D.what₂.LL
      ThK := fun v i => shortSpan (recPJ (h v) ((i : ℕ) + 1) (inR_succ i)) (κ i) (z i)
      Th0 := fun v i => thetaEig (h v) ((i : ℕ) + 1) (κ i) (z i) O₁.U O₁.ψ fun g => ℓ i (inc g) }
  exact ⟨O', z, fun i g f => ρ i g f, y, fun v i =>
    ⟨{ Ms_eq := (H v i).Ms_eq, rho_eq := (H v i).rho_eq, Th_eq := rfl, σ_eq := rfl, ThK_eq := rfl, act_eq := hρ v i,
       U_eq := (H v i).U_eq, ψ_eq := (H v i).ψ_eq, e_eq := (H v i).e_eq, V₀_eq := (H v i).V₀_eq, Th0_eq := rfl,
       ThJ_eq := (H v i).ThJ_eq, X₃_eq := (H v i).X₃_eq, Mt_eq := (H v i).Mt_eq, θ'_eq := (H v i).θ'_eq,
       eX_eq := (H v i).eX_eq, pr_eq := (H v i).pr_eq }, ha v i⟩⟩
end GlobalTheory.RealIndexBound
