-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.exists_eq_smul_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:15.242359+00:00
-- url     : https://prove2.me/submissions/84ad766a-c168-4c6e-8f69-e35a58439fd5

import Mathlib
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZero
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Theorems.hex_6e.hex_51.Thm_GlobalTheory_ThetaUnit_secScal_one_iff
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_e5.hex_6e.Thm_GlobalTheory_ConstFam_expandsAt_smul
import Theorems.hex_0c.hex_09.Thm_GlobalTheory_ConstFam_pullOver_injective_of_dominant
import Theorems.hex_d9.hex_c1.Thm_GlobalTheory_ExtUnique_spec_fractionRing
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FamFree_eq_of_eq_add_nsmul
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_FieldBaseChange_secScal_iff
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.ThetaUnit
theorem _root_.solution (hG : GlobalFnsSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R) (U : Unif I D A G)
    {σ : SecOver G.hom (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ)))}
    {f : ∀ α, SecBMod D.toPre 1 α} (hE : ∀ e, U.ExpandsAt e 1 σ f) {Φ : Fam D.toPre (FractionRing R) 1}
    (hf : ∀ α, resF D.toPre (FractionRing R) 1 α (f α) = famComp D.toPre (FractionRing R) 1 α Φ)
    (hgen : ∀ t : SecBMod D.toPre 1 0, ∃ b : R, t = b • f 0)
    (s : SecOver G.hom (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ)))) :
    ∃ b : R, s = b • σ := by
  have hsm := U.smooth
  have h := GlobalTheory.ExtUnique.spec_fractionRing R (FractionRing R)
  have : IsSchemeTheoreticallyDominant (jK R) := h.2
  have : QuasiCompact (jK R) := h.1
  have : IsSchemeTheoreticallyDominant (pullback.fst G.hom (jK R)) :=
    .of_isPullback (IsPullback.of_hasPullback G.hom (jK R)).flip
  have hp : pullback.fst G.hom (jK R) ≫ G.hom =
      pullback.snd G.hom (jK R) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) := pullback.condition
  have hφ : ∀ k : Fin 1, (fun _ : Fin 1 => pullback.fst G.hom (jK R)) k =
      pullback.fst G.hom (jK R) ≫ (fun _ : Fin 1 => 𝟙 G.left) k := fun _ => (Category.comp_id _).symm
  have hρ := pullOver_injective_of_dominant U.LG.L (fun _ : Fin 1 => ((1 : ℕ) : ℤ)) hp hφ
  set ρ := pullOver U.LG.L (fun _ : Fin 1 => ((1 : ℕ) : ℤ)) hp hφ with hρdef
  have hS := fun s₁ s₂ c => secScal_iff hp hφ (ε := fun _ : Fin 1 => ((1 : ℕ) : ℤ)) U.LG.isLB s₁ s₂
    (pullback.snd G.hom (jK R) ≫ jK R) (algebraMap R (FractionRing R)) rfl c
  have one₁ : scal (pullback.snd G.hom (jK R) ≫ jK R) (1 : R) = 1 := by rw [scal, map_one, map_one]
  have one₂ : scal (DegPre.BF D.toPre (FractionRing R)).hom (1 : R) = 1 := by rw [scal, map_one, map_one]
  obtain ⟨Ψ, hΨ, -⟩ := (U.expand 1 le_rfl).1 (ρ s)
  obtain ⟨g, -, hg⟩ := IntegralExpansionLocal.main R I hI D A G U.toUnifPre 1 s (ρ s)
    (one₁ ▸ (hS _ _ 1).2 (by rw [map_one, one_smul])) Ψ hΨ
  obtain ⟨b, hb⟩ := hgen (g 0)
  have h₀ : Ψ = toF (R := R) (FractionRing R) b • Φ := by
    refine fam_ext fun χ i => congrArg (fun q => LB.Sec.f q i) (?_ : Ψ.s χ = (_ : Fam _ _ _).s χ)
    refine FamFree.eq_of_eq_add_nsmul hG _ _ (α := 0) ⟨χ, by rw [zero_add, one_smul]⟩ ?_
    have e := (secScal_one_iff D.toPre Ψ 0 _).1 (hg 0)
    rw [hb, map_smulₛₗ, hf, ← map_smul] at e
    exact e.symm
  have hX : U.toUnifPre.Expands 1 (ρ (b • σ)) Ψ :=
    ⟨1, one_ne_zero, (b • σ :), (b • f :), (hS _ _ _).2 (by rw [map_one, one_smul]),
      fun χ => one₂ ▸ (secScal_one_iff D.toPre Ψ χ _).2 (by
        rw [h₀, Pi.smul_apply, map_smulₛₗ, hf, ← map_smul]),
      fun e => expandsAt_smul U.toUnifPre b (hE e)⟩
  exact ⟨b, hρ (((U.expand 1 le_rfl).2 Ψ).unique hΨ hX)⟩
end GlobalTheory.ThetaUnit
