-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.exists_units_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:23.622576+00:00
-- url     : https://prove2.me/submissions/876b4de8-9823-4eae-af47-7b8bb6cf1498

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Theorems.hex_f0.hex_00.Thm_GlobalTheory_KS_AdjDlog_exists_units
import Theorems.hex_e4.hex_cf.Thm_GlobalTheory_KS_AdjDlog_preimage_eq
import Theorems.hex_2a.hex_44.Thm_GlobalTheory_KS_AdjDlog_zsec_tangent
import Theorems.hex_63.hex_89.Thm_GlobalTheory_KS_AdjDlog_transl_preimage
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_KS_AdjDlog_psum_two
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {K : Type} [Field K] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A]
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution {X : Scheme.{0}} (m : A.left ⟶ X) {L : LB X} (hL : L.IsLB) (M : LB A.left) (hM : M.IsLB)
    (hML : LBIso M (L.pull m)) (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f'] {v : epsR K ⟶ A} (hv : IsTangent v)
    (H : LBIso (cubeLB A ![fst A A ≫ f, snd A A] M) (cubeLB A ![fst A A, snd A A ≫ f'] M)) :
    ∃ W : ∀ i k, Γ((epsR K ⊗ A).left, (snd (epsR K) A).left ⁻¹ᵁ (m ⁻¹ᵁ L.U i) ⊓
        (snd (epsR K) A).left ⁻¹ᵁ (f.left ⁻¹ᵁ m ⁻¹ᵁ L.U k))ˣ,
      ∀ i k i' k' (O : (epsR K ⊗ A).left.Opens),
        O ≤ (snd (epsR K) A).left ⁻¹ᵁ (m ⁻¹ᵁ L.U i) ⊓ (snd (epsR K) A).left ⁻¹ᵁ (f.left ⁻¹ᵁ m ⁻¹ᵁ L.U k) →
        O ≤ (snd (epsR K) A).left ⁻¹ᵁ (m ⁻¹ᵁ L.U i') ⊓ (snd (epsR K) A).left ⁻¹ᵁ (f.left ⁻¹ᵁ m ⁻¹ᵁ L.U k') →
      rsT (W i k).val O * pbT ((snd (epsR K) A ≫ 𝟙 A).left ≫ m) (L.g i i').val O *
          pbT (((fst (epsR K) A ≫ v) * (snd (epsR K) A ≫ f)).left ≫ m) (L.g k k').val O =
        pbT (((fst (epsR K) A ≫ v ≫ f') * (snd (epsR K) A ≫ 𝟙 A)).left ≫ m) (L.g i i').val O *
          pbT ((snd (epsR K) A ≫ f).left ≫ m) (L.g k k').val O * rsT (W i' k').val O := by
  have hv' : IsTangent (v ≫ f') := by
    have h₁ : zpt K ≫ v = η[A] := Over.OverMorphism.ext hv
    have h₂ : zpt K ≫ v ≫ f' = η[A] := by rw [← Category.assoc, h₁, IsMonHom.one_hom]
    exact congrArg (fun z => z.left) h₂
  obtain ⟨w, hw⟩ := hML
  let h : epsR K ⊗ A ⟶ A ⊗ A := lift (snd (epsR K) A) (fst (epsR K) A ≫ v)
  let x : Fin 2 → (epsR K ⊗ A ⟶ A) := ![snd (epsR K) A ≫ f, fst (epsR K) A ≫ v]
  let x' : Fin 2 → (epsR K ⊗ A ⟶ A) := ![snd (epsR K) A ≫ 𝟙 A, fst (epsR K) A ≫ v ≫ f']
  have pull : ∀ (y : Fin 2 → (A ⊗ A ⟶ A)) (z : Fin 2 → (epsR K ⊗ A ⟶ A)), (∀ i, h ≫ y i = z i) → ∀ I : Sq,
      (psum A z I.down).left = h.left ≫ (psum A y I.down).left := fun y z e I =>
    congrArg (fun t => t.left) ((congrArg (fun t => psum A t I.down) (funext e).symm).trans
      (psum_hom (preHom h) y I.down).symm)
  have H₁ : LBIso (cubeLB A x M) (cubeLB A x' M) :=
    H.chartPull (chartPullSame M _ _ sqε h.left (pull _ x fun i => by fin_cases i <;> simp [h, x]))
      (chartPullSame M _ _ sqε h.left (pull _ x' fun i => by fin_cases i <;> simp [h, x']))
  have a := iso_linComb ((isGen_iff w).1 hw) (fun I : Sq => (psum A x I.down).left) sqε
  have a' := iso_linComb ((isGen_iff w).1 hw) (fun I : Sq => (psum A x' I.down).left) sqε
  have H₂ := LBIso.trans (DVR.linComb_isLB _ hL _ _) (DVR.linComb_isLB _ hM _ _) (DVR.linComb_isLB _ hL _ _) a.symm
    (LBIso.trans (DVR.linComb_isLB _ hM _ _) (DVR.linComb_isLB _ hM _ _) (DVR.linComb_isLB _ hL _ _) H₁ a')
  let pt : (𝟙_ (Over (Sp K))).left := (⊥ : PrimeSpectrum K)
  obtain ⟨i₀, hi₀⟩ := exists_chart hL ((η[A].left ≫ m) pt)
  have top : ∀ t : epsR K ⊗ A ⟶ A, zsec A ≫ t = 1 → ⊤ ≤ (t.left ≫ m) ⁻¹ᵁ L.U i₀ := by
    intro t ht
    have e : zsec A ≫ t = zsec A ≫ toUnit _ ≫ η[A] := by
      rw [ht, Hom.one_def, ← Category.assoc, toUnit_unique (zsec A ≫ toUnit _) (toUnit _)]
    rw [preimage_eq A (h' := (toUnit (epsR K ⊗ A)).left ≫ η[A].left ≫ m)
      (congrArg (fun z => z.left ≫ m) e)]
    intro y _
    have : (toUnit (epsR K ⊗ A)).left y = pt := Subsingleton.elim (α := PrimeSpectrum K) _ _
    change (η[A].left ≫ m) ((toUnit (epsR K ⊗ A)).left y) ∈ L.U i₀
    rw [this]; exact hi₀
  obtain ⟨p₀, p₁, p₂, p₃⟩ := psum_two A (snd (epsR K) A ≫ f) (fst (epsR K) A ≫ v)
  obtain ⟨p₀', p₁', p₂', p₃'⟩ := psum_two A (snd (epsR K) A ≫ 𝟙 A) (fst (epsR K) A ≫ v ≫ f')
  have R := exists_units hL _ _ i₀ H₂ (top _ (by rw [p₀, MonObj.comp_one])) (top _ (by rw [p₂, zsec_tangent A hv]))
    (top _ (by rw [p₀', MonObj.comp_one])) (top _ (by rw [p₂', zsec_tangent A hv']))
    (fun k => (snd (epsR K) A).left ⁻¹ᵁ (f.left ⁻¹ᵁ m ⁻¹ᵁ L.U k)) (fun i => (snd (epsR K) A).left ⁻¹ᵁ (m ⁻¹ᵁ L.U i))
    (fun k => by
      change _ ≤ (psum A _ _).left ⁻¹ᵁ m ⁻¹ᵁ L.U k
      rw [p₁]; exact le_rfl)
    (fun k => by
      change _ ≤ (psum A _ _).left ⁻¹ᵁ m ⁻¹ᵁ L.U k
      rw [p₃, transl_preimage A hv])
    (fun k => by
      change _ ≤ (psum A _ _).left ⁻¹ᵁ m ⁻¹ᵁ L.U k
      rw [p₁', Category.comp_id])
    (fun k => by
      change _ ≤ (psum A _ _).left ⁻¹ᵁ m ⁻¹ᵁ L.U k
      rw [p₃', transl_preimage A hv']; exact le_rfl)
  obtain ⟨W, hW⟩ := R
  refine ⟨W, fun i k i' k' O hO hO' => ?_⟩
  have r := hW i k i' k' O hO hO'
  dsimp only at r
  rw [show psum A x {0} = _ from p₁, show psum A x {0, 1} = _ from p₃, show psum A x' {0} = _ from p₁',
    show psum A x' {0, 1} = _ from p₃'] at r
  exact r
end GlobalTheory.KS.AdjDlog
