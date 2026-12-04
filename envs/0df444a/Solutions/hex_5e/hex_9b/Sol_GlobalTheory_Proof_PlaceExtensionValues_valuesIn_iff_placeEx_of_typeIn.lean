-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.valuesIn_iff_placeEx_of_typeIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:12.412193+00:00
-- url     : https://prove2.me/submissions/6e743d6c-6257-4577-a90f-1bd91e778117

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_bc.hex_73.Thm_GlobalTheory_Proof_PlaceExtensionValues_ext_stable
import Theorems.hex_4f.hex_40.Thm_GlobalTheory_Proof_PlaceExtensionValues_isCoefExt_iff_c0BC
import Theorems.hex_af.hex_6f.Thm_GlobalTheory_Proof_PlaceExtensionValues_placeEx_iff
import Theorems.hex_83.hex_69.Thm_GlobalTheory_Proof_PlaceExtensionValues_placeEx_of_valuesIn
import Theorems.hex_36.hex_1b.Thm_GlobalTheory_Proof_PlaceExtensionValues_formFn_law

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.FWT
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T)
  {K' : Type} [Field K'] {σ' : K' →+* ℂ}
variable (c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W)
variable {R i t c'}
variable {gramR : Matrix (Fin D.sp.X'.rank) (Fin D.sp.X'.rank) D.host.E}
  {c0R : VV D.what₂.LL (fun τ => Bridge.lamRdef (Ptw D) τ) →ₛₗ[D.what₂.embLL] R.cX.coef.W}
  {c0L : ∀ i : Fin D.R.m, VsV D i D.what₂.LL →ₛₗ[D.what₂.embLL] (R.cV i).coef.W} {jL : D.what₂.LL →+* K'}
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution (hV : R.models_HV)
    (hT : Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ) (FWT.lamV D)
      gramR c0R c0L) (hc : CoefficientBaseChange R i jL σ' (c0L i) c')
    {Cl : Type} {h : Cl → GA D (Vc D i)} {J' : Subgroup (Bridge.Gf (Vc D i))} (hJ : J' ≤ levJ R i t)
    (hr : Bridge.IsReps (Bridge.ratF (Vc D i)) J' (fun k => fin _ (h k))) (hχ : TypeIn R i t σ' J') :
    ValuesIn R i t c' ↔ PlaceEx R i t h c' := by
  refine ⟨fun H => placeEx_of_valuesIn R i t c' H h, fun H x g => ?_⟩
  obtain ⟨c, ⟨γ, k, hg⟩, -⟩ := hr g
  obtain ⟨v, hv⟩ := (placeEx_iff R i t c' h).1 H x c
  obtain ⟨a, ha⟩ := hχ ⟨k, hJ k.2⟩ k.2
  obtain ⟨γE, hγ⟩ : ∃ γE, Bridge.IsRatMat (Vc D i) γ γE := by
    obtain ⟨g, hg⟩ := γ.2
    exact ⟨g, hg.2.symm⟩
  obtain ⟨u, hu⟩ := ext_stable ((isCoefExt_iff_c0BC R i jL (c0L i) c').2 hc) ((R.cV i).coef.ρ γ)
    (fun w => ⟨_, (hT.mapL i).1 γ γE hγ w⟩) v
  refine ⟨a • u, ?_⟩
  have hl := formFn_law hV x γ (fin _ (h c)) ⟨k, hJ k.2⟩
  rw [map_smulₛₗ, hu, hv, ha, hg]
  exact hl.symm
end GlobalTheory.Proof.PlaceExtensionValues
