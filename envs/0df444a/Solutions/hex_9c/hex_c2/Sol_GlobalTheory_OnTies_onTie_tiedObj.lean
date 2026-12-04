-- Prove2me | solution 1 for GlobalTheory.OnTies.onTie_tiedObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:02.161429+00:00
-- url     : https://prove2.me/submissions/971569a8-87a1-470f-8523-62cfebd9748f

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_d3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRepIsLevAct
import Definitions.hex_b0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TiedRecordExistsOfActionPin
import Theorems.hex_4a.hex_55.Thm_GlobalTheory_OnTies_cuspRep_tmul
import Theorems.hex_6b.hex_4d.Thm_GlobalTheory_OnTies_toForms_symm
import Theorems.hex_61.hex_14.Thm_GlobalTheory_OnTies_isClassSum_classSumCoord
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_44.hex_76.Thm_GlobalTheory_OnTies_charInt_coe
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {T : Full D} [inst : Algebra T.J.Q.c.F D.what₂.LL] {R : RealDat D A T.J.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
variable (h : LawsP T.toTop) (fw : FWTie T.J R κ v₀) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D)
  (r : HeightOneSpectrum (𝓞 D.what₂.LL) → RunData T.J) (hr : ∀ v, LawsP (r v).full.toTop)
  (p : HeightOneSpectrum (𝓞 D.what₂.LL) → ℕ)
  {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
  (ι : Bs.J → Fin D.R.m) (wL wF : ∀ i, WeightFamilies.Wt D ((ι i : ℕ) + 1)) (nT : ℕ) (inc : P →* G)
  (ℓ : ∀ i, G → (LaMod (T.Q.Dw ((ι i : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι i : ℕ) + 1)) T.Q.l))
  (U : Subgroup G) (ψ : U →* D.what₂.LLˣ) (ph : HeightOneSpectrum (𝓞 D.what₂.LL) → Bs.J → ℂ)
  (ρ : ∀ i, Representation (recB h.toLawsCore).KO P ((recB h.toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i))))
  (O : OnObj S P oc)
  (z : ∀ i, (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
    D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι i : ℕ) + 1) (κ (ι i)))
namespace GlobalTheory.OnTies
theorem _root_.solution
    (hρ : ∀ i, IsLevAct T.toTop h ((ι i : ℕ) + 1) (κ (ι i)) (fun g => ℓ i (inc g)) fun g F => ρ i g F)
    (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (i : Bs.J) :
    OnTie (T := (r v).full) (inst := inst) (R := R) (hr v) fw hinj EX (p v) (ι i) (wL i) (wF i) nT
      (objectActionInstance h fw hinj EX r hr p ι wL wF nT inc ℓ U ψ ph ρ O z) v i (z i) (fun g F => ρ i g F) inc (ℓ i) U ψ (ph v i)
      (LinearEquiv.refl _ _) where
  Ms_eq := rfl
  rho_eq := cuspRep_tmul (recB h.toLawsCore) (z i) (ρ i)
  Th_eq := rfl
  σ_eq := rfl
  ThK_eq := rfl
  act_eq := hρ i
  U_eq := rfl
  ψ_eq := charInt_coe inc U ψ
  e_eq := LinearMap.ext fun _ => toForms_symm h fw (ι i) (z i) _
  V₀_eq := rfl
  Th0_eq := rfl
  ThJ_eq := rfl
  X₃_eq := rfl
  Mt_eq := rfl
  θ'_eq H := isClassSum_classSumCoord h fw U ψ (ι i) (z i) (R.mu v) (ph v i) H
  eX_eq := rfl
  pr_eq := by
    change orthProj _ (perpOf _ (LinearMap.ker _)) = orthProj _ (perpOf _ ((LinearMap.ker _).map LinearMap.id))
    rw [Submodule.map_id]
    rfl
end GlobalTheory.OnTies
