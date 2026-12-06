-- Prove2me | solution 1 for GlobalTheory.ShortBlock.shortValAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:06:33.445905+00:00
-- url     : https://prove2.me/submissions/9e3c2ca7-b740-4120-aece-1df900bc2f7f

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_57.hex_c2.Thm_GlobalTheory_FramedBaseChange_spMap_spMap
import Theorems.hex_a2.hex_50.Thm_GlobalTheory_ShortBlock_finsum_block
import Theorems.hex_13.hex_03.Thm_GlobalTheory_ShortBlock_geoInj_append
import Theorems.hex_1d.hex_e7.Thm_GlobalTheory_ShortBlock_inZh_append
import Theorems.hex_e9.hex_16.Thm_GlobalTheory_ShortBlock_mIdx_block
import Theorems.hex_c2.hex_0f.Thm_GlobalTheory_ShortBlock_sum_blockPoly
import Theorems.hex_59.hex_82.Thm_GlobalTheory_ShortBlock_totalDegree_blockPoly
import Theorems.hex_8e.hex_19.Thm_GlobalTheory_ShortBlock_zCard_block
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_ShortCompare_exists_pull
import Theorems.hex_7b.hex_48.Thm_GlobalTheory_ShortValue_finite_levelQuotient
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
private theorem exists_faithfullyFlat_refinement {S S₁ S₂ : Type} [CommRing S] [Algebra c.F S] [CommRing S₁] [Algebra c.F S₁]
    [CommRing S₂] [Algebra c.F S₂] (φ₁ : S →ₐ[c.F] S₁) (φ₂ : S →ₐ[c.F] S₂) (h₁ : φ₁.FaithfullyFlat)
    (h₂ : φ₂.FaithfullyFlat) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra c.F T) (ψ₁ : S₁ →ₐ[c.F] T) (ψ₂ : S₂ →ₐ[c.F] T),
      ψ₁.comp φ₁ = ψ₂.comp φ₂ ∧ (ψ₁.comp φ₁).FaithfullyFlat := by
  let _ : Algebra S S₁ := φ₁.toRingHom.toAlgebra
  let _ : Algebra S S₂ := φ₂.toRingHom.toAlgebra
  have _ : Module.FaithfullyFlat S S₁ := h₁
  have _ : Module.FaithfullyFlat S S₂ := h₂
  let _ : Algebra c.F (TensorProduct S S₁ S₂) :=
    ((algebraMap S (TensorProduct S S₁ S₂)).comp (algebraMap c.F S)).toAlgebra
  have hl : ∀ s : S, (φ₁ s ⊗ₜ[S] (1 : S₂)) = algebraMap S (TensorProduct S S₁ S₂) s := fun s =>
    (Algebra.TensorProduct.algebraMap_apply s).symm
  have hr : ∀ s : S, ((1 : S₁) ⊗ₜ[S] φ₂ s) = algebraMap S (TensorProduct S S₁ S₂) s := fun s =>
    (Algebra.TensorProduct.algebraMap_apply' s).symm
  let ψ₁ : S₁ →ₐ[c.F] TensorProduct S S₁ S₂ :=
    { Algebra.TensorProduct.includeLeftRingHom with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
          Algebra.TensorProduct.includeLeftRingHom_apply]
        rw [← φ₁.commutes r, hl]
        rfl }
  let ψ₂ : S₂ →ₐ[c.F] TensorProduct S S₁ S₂ :=
    { (Algebra.TensorProduct.includeRight : S₂ →ₐ[S] TensorProduct S S₁ S₂).toRingHom with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        rw [← φ₂.commutes r, hr]
        rfl }
  have heq : ψ₁.comp φ₁ = ψ₂.comp φ₂ := by
    ext s
    change φ₁ s ⊗ₜ[S] (1 : S₂) = (1 : S₁) ⊗ₜ[S] φ₂ s
    rw [hl, hr]
  refine ⟨TensorProduct S S₁ S₂, inferInstance, inferInstance, ψ₁, ψ₂, heq, ?_⟩
  have hc : (ψ₁.comp φ₁).toRingHom = algebraMap S (TensorProduct S S₁ S₂) := by
    ext s
    exact hl s
  change RingHom.FaithfullyFlat (ψ₁.comp φ₁).toRingHom
  rw [hc, RingHom.faithfullyFlat_algebraMap_iff]
  exact Module.FaithfullyFlat.trans S S₁ (TensorProduct S S₁ S₂)
end GlobalTheory.ShortBlock
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
private theorem PPx_le_preimage {S T : Type} [CommRing S] [CommRing T] (x : Sp S ⟶ Xo.X) (x' : Sp T ⟶ Xo.X)
    (pm : (Over.mk x' ⊗ Xo.univ.t.G).left ⟶ (Over.mk x ⊗ Xo.univ.t.G).left)
    (h : pm ≫ Over.Hom.left (snd (Over.mk x) Xo.univ.t.G) = Over.Hom.left (snd (Over.mk x') Xo.univ.t.G))
    (i : Fin 1 → Xo.univ.t.PP.L.ι) : (PPx x').U i ≤ pm ⁻¹ᵁ (PPx x).U i := by
  unfold PPx LPow LB.LinComb
  dsimp only
  unfold LB.wchart
  intro p hp
  rw [← h] at hp
  simp only [Scheme.Hom.comp_base, TopologicalSpace.Opens.mem_mk, Set.mem_iInter, Set.mem_preimage] at hp
  simpa using hp
end GlobalTheory.ShortBlock
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
private theorem dualMap_comp_jet_harmonics {S T U : Type} [CommRing S] [CommRing T] [CommRing U] (φ : S →+* T) (ψ : T →+* U) :
    dualMap (ψ.comp φ) = (dualMap ψ).comp (dualMap φ) := by
  unfold dualMap
  ext x <;> simp
end GlobalTheory.ShortBlock
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
private theorem frMap_cancel' {S T U : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
    [CommRing U] [Algebra c.F U] {φ : S →ₐ[c.F] T} {ψ : T →ₐ[c.F] U} {y : FrPt Xo c S} {y' : FrPt Xo c T}
    {y'' : FrPt Xo c U} (h₁ : FrMap φ y y') (h₂ : FrMap (ψ.comp φ) y y'') : FrMap ψ y' y'' := by
  obtain ⟨hx₁, hu₁, pm₁, hs₁, hf₁, ha₁⟩ := h₁
  obtain ⟨hx₂, hu₂, pm₂, hs₂, hf₂, ha₂⟩ := h₂
  have hx : y''.x = spMap ψ.toRingHom ≫ y'.x := by
    rw [hx₂, hx₁, ← Category.assoc, FramedBaseChange.spMap_spMap]
    rfl
  refine ⟨hx, ?_, ?_⟩
  · intro τ i
    rw [hu₂, hu₁, ← Category.assoc, FramedBaseChange.spMap_spMap, ← dualMap_comp_jet_harmonics]
    rfl
  · have tf : ∀ {R : Type} [CommRing R] (x : Sp R ⟶ Xo.X),
        Over.Hom.left (fst (Over.mk x) Xo.univ.t.G) = Limits.pullback.fst x Xo.univ.t.G.hom := fun _ => rfl
    have ts : ∀ {R : Type} [CommRing R] (x : Sp R ⟶ Xo.X),
        Over.Hom.left (snd (Over.mk x) Xo.univ.t.G) = Limits.pullback.snd x Xo.univ.t.G.hom := fun _ => rfl
    rw [tf, tf] at hf₁ hf₂
    rw [ts, ts] at hs₁ hs₂
    let pm : Gx y''.x ⟶ Gx y'.x := Limits.pullback.lift
      (Limits.pullback.fst y''.x Xo.univ.t.G.hom ≫ spMap ψ.toRingHom) (Limits.pullback.snd y''.x Xo.univ.t.G.hom)
      (by
        change (Limits.pullback.fst y''.x Xo.univ.t.G.hom ≫ spMap ψ.toRingHom) ≫ y'.x = _
        rw [Category.assoc, ← hx]
        exact Limits.pullback.condition)
    have hsn : pm ≫ Limits.pullback.snd y'.x Xo.univ.t.G.hom = Limits.pullback.snd y''.x Xo.univ.t.G.hom :=
      Limits.pullback.lift_snd _ _ _
    have hfn : pm ≫ Limits.pullback.fst y'.x Xo.univ.t.G.hom =
        Limits.pullback.fst y''.x Xo.univ.t.G.hom ≫ spMap ψ.toRingHom :=
      Limits.pullback.lift_fst _ _ _
    have hpm : pm ≫ pm₁ = pm₂ := by
      apply Limits.pullback.hom_ext
      · simp only [Over.mk_hom]
        rw [Category.assoc, hf₁, ← Category.assoc, hfn, Category.assoc, FramedBaseChange.spMap_spMap, hf₂]
        rfl
      · simp only [Over.mk_hom]
        rw [Category.assoc, hs₁, hsn, hs₂]
    refine ⟨pm, ?_, ?_, ?_⟩
    · rw [ts, ts]
      exact hsn
    · rw [tf, tf]
      exact hfn
    · intro i h
      have e₁ := PPx_le_preimage y.x y'.x pm₁ (by rw [ts, ts]; exact hs₁) i
      have e₂ := PPx_le_preimage y.x y''.x pm₂ (by rw [ts, ts]; exact hs₂) i
      rw [← ha₁ i e₁, ← ha₂ i e₂, ← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
      have key : ∀ (g : Gx y''.x ⟶ Gx y.x) (hg : g = pm₂) (hh : (PPx y''.x).U i ≤ g ⁻¹ᵁ (PPx y.x).U i),
          (Scheme.Hom.appLE g ((PPx y.x).U i) ((PPx y''.x).U i) hh).hom (y.s.f i) =
            (Scheme.Hom.appLE pm₂ ((PPx y.x).U i) ((PPx y''.x).U i) e₂).hom (y.s.f i) := by
        rintro g rfl hh
        rfl
      exact key _ hpm _
end GlobalTheory.ShortBlock
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
private theorem frMap_comp' {S T U : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
    [CommRing U] [Algebra c.F U] {φ : S →ₐ[c.F] T} {ψ : T →ₐ[c.F] U} {y : FrPt Xo c S} {y' : FrPt Xo c T}
    {y'' : FrPt Xo c U} (h₁ : FrMap φ y y') (h₂ : FrMap ψ y' y'') : FrMap (ψ.comp φ) y y'' := by
  obtain ⟨hx₁, hu₁, pm₁, hs₁, hf₁, ha₁⟩ := h₁
  obtain ⟨hx₂, hu₂, pm₂, hs₂, hf₂, ha₂⟩ := h₂
  refine ⟨?_, ?_, pm₂ ≫ pm₁, ?_, ?_, ?_⟩
  · rw [hx₂, hx₁, ← Category.assoc, FramedBaseChange.spMap_spMap]
    rfl
  · intro τ i
    rw [hu₂, hu₁, ← Category.assoc, FramedBaseChange.spMap_spMap, ← dualMap_comp_jet_harmonics]
    rfl
  · rw [Category.assoc, hs₁, hs₂]
  · rw [Category.assoc, hf₁, ← Category.assoc, hf₂, Category.assoc, FramedBaseChange.spMap_spMap]
    rfl
  · intro i h
    have e₁ := PPx_le_preimage y.x y'.x pm₁ hs₁ i
    have e₂ := PPx_le_preimage y'.x y''.x pm₂ hs₂ i
    rw [← Scheme.Hom.appLE_comp_appLE pm₂ pm₁ _ _ _ e₁ e₂, CommRingCat.hom_comp, RingHom.comp_apply,
      ha₁ i e₁, ha₂ i e₂]
end GlobalTheory.ShortBlock
end
end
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
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution (hC : ChartIndepSt2) [StarRing (𝓞 E)] (nab : NabV Xo c) (hn : IsNab Xo c nab)
    {n₁ n₂ : ℕ} {Λ₁ : GenLat E n₁} {Λ₂ : GenLat E n₂} {N : ℕ} {a₁ a₂ : (E →+* ℂ) × ℕ → ℕ}
    {P₁ : MvPolynomial (LtN Dw n₁) c.F} {P₂ : MvPolynomial (LtN Dw n₂) c.F}
    (p₁ : P₁ ∈ harmL c Λ₁ a₁) (p₂ : P₂ ∈ harmL c Λ₂ a₂)
    (w₁ : (Fin n₁ → LevQ Dw l) → c.F) (w₂ : (Fin n₂ → LevQ Dw l) → c.F)
    {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) {v₁ v₂ : S}
    (h₁ : ShortValAt Xo c nab w₁ Λ₁ 1 N P₁ y v₁) (h₂ : ShortValAt Xo c nab w₂ Λ₂ 1 N P₂ y v₂) :
    ShortValAt Xo c nab (BlockLatticeAdmissibility.blockDat w₁ w₂) (BlockLatticeAdmissibility.blockLat Λ₁ Λ₂) 1 N (BlockLatticeAdmissibility.blockPoly P₁ P₂) y (v₁ * v₂) := by
  have hH₁ : P₁ ∈ HHa Dw.mult n₁ c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a₁ (τ, i)) := by
    unfold harmL at p₁
    exact p₁.1
  have hH₂ : P₂ ∈ HHa Dw.mult n₂ c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a₂ (τ, i)) := by
    unfold harmL at p₂
    exact p₂.1
  unfold ShortValAt at h₁ h₂
  obtain ⟨S₁, _, _, φ₁, y₁, z₁, tp₁, F₁, hφ₁, hm₁, hz₁, hg₁, ht₁, hF₁, hv₁⟩ := h₁
  obtain ⟨S₂, _, _, φ₂, y₂, z₂, tp₂, F₂, hφ₂, hm₂, hz₂, hg₂, ht₂, hF₂, hv₂⟩ := h₂
  obtain ⟨T, _, _, ψ₁, ψ₂, heq, hff⟩ := exists_faithfullyFlat_refinement φ₁ φ₂ hφ₁ hφ₂
  obtain ⟨yT, hyT⟩ := FramedBaseChange.exists_frMap abelianSchemeLaws_all.1 E H Dw l Xo c S₁ T ψ₁ y₁
  have hmT : FrMap (ψ₁.comp φ₁) y yT := frMap_comp' hm₁ hyT
  have hyT₂ : FrMap ψ₂ y₂ yT := frMap_cancel' hm₂ (heq ▸ hmT)
  obtain ⟨z₁', tp₁', F₁', hz₁', hg₁', ht₁', hF₁', hs₁'⟩ :=
    ShortCompare.exists_pull hC nab hn Λ₁ N a₁ P₁ hH₁ ψ₁ y₁ yT hyT z₁ tp₁ F₁ hz₁ hg₁ ht₁ hF₁
  obtain ⟨z₂', tp₂', F₂', hz₂', hg₂', ht₂', hF₂', hs₂'⟩ :=
    ShortCompare.exists_pull hC nab hn Λ₂ N a₂ P₂ hH₂ ψ₂ y₂ yT hyT₂ z₂ tp₂ F₂ hz₂ hg₂ ht₂ hF₂
  have hzc := zCard_block Λ₁ Λ₂ N (Dw.p + Dw.q)
  let e : Fin ((BlockLatticeAdmissibility.blockLat Λ₁ Λ₂).zCard N (Dw.p + Dw.q)) ≃
      Fin (Λ₁.zCard N (Dw.p + Dw.q)) × Fin (Λ₂.zCard N (Dw.p + Dw.q)) :=
    (finCongr hzc).trans finProdFinEquiv.symm
  unfold ShortValAt
  refine ⟨T, inferInstance, inferInstance, ψ₁.comp φ₁, yT,
    fun i => Fin.append (z₁' (e i).1) (z₂' (e i).2),
    fun q => Fin.append (tp₁' (fun j => q (Fin.castAdd n₂ j))) (tp₂' (fun j => q (Fin.natAdd n₁ j))),
    fun q i => Fin.append (F₁' (fun j => q (Fin.castAdd n₂ j)) (e i).1) (F₂' (fun j => q (Fin.natAdd n₁ j)) (e i).2),
    hff, hmT, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact inZh_append (hz₁' _) (hz₂' _)
  · exact geoInj_append e hg₁' hg₂'
  · intro q b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left]
      exact ht₁' _ j
    · simp only [Fin.append_right]
      exact ht₂' _ j
  · intro q i b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [Fin.append_left]
      exact hF₁' _ _ j
    · simp only [Fin.append_right]
      exact hF₂' _ _ j
  · have hψφ : ∀ s, (ψ₁.comp φ₁) s = ψ₁ (φ₁ s) := fun s => rfl
    have hψφ₂ : ∀ s, ψ₁ (φ₁ s) = ψ₂ (φ₂ s) := fun s => by rw [← hψφ, heq]; rfl
    rw [map_mul, hψφ, hψφ, hψφ₂ v₂, hv₁, hv₂]
    have fin₁ := GlobalTheory.ShortValue.finite_levelQuotient Dw l
    simp only [map_mul ψ₁, map_mul ψ₂, AlgHom.commutes]
    rw [map_finsum ψ₁ (Set.toFinite _), map_finsum ψ₂ (Set.toFinite _)]
    simp only [map_mul ψ₁, map_mul ψ₂, AlgHom.commutes, hs₁', hs₂']
    have key : ∀ (q : Fin (n₁ + n₂) → LevQ Dw l) (i : Fin ((BlockLatticeAdmissibility.blockLat Λ₁ Λ₂).zCard N (Dw.p + Dw.q))),
        (∑ m ∈ (BlockLatticeAdmissibility.blockPoly P₁ P₂).support, algebraMap c.F T ((BlockLatticeAdmissibility.blockPoly P₁ P₂).coeff m) *
          ∏ b, nab yT ((N : ℤ) ^ 2) (Fin.append (F₁' (fun j => q (Fin.castAdd n₂ j)) (e i).1)
            (F₂' (fun j => q (Fin.natAdd n₁ j)) (e i).2) b) (colOf m b)) =
        (∑ m ∈ P₁.support, algebraMap c.F T (P₁.coeff m) *
          ∏ b, nab yT ((N : ℤ) ^ 2) (F₁' (fun j => q (Fin.castAdd n₂ j)) (e i).1 b) (colOf m b)) *
        ∑ m ∈ P₂.support, algebraMap c.F T (P₂.coeff m) *
          ∏ b, nab yT ((N : ℤ) ^ 2) (F₂' (fun j => q (Fin.natAdd n₁ j)) (e i).2 b) (colOf m b) :=
      fun q i => sum_blockPoly (fun F m => nab yT ((N : ℤ) ^ 2) F m) _ _ P₁ P₂
    simp only [key, BlockLatticeAdmissibility.blockDat]
    have hfb := finsum_block (K := c.F) (S := T) e w₁ w₂
      (fun q j => ∑ m ∈ P₁.support, algebraMap c.F T (P₁.coeff m) * ∏ b, nab yT ((N : ℤ) ^ 2) (F₁' q j b) (colOf m b))
      (fun q j => ∑ m ∈ P₂.support, algebraMap c.F T (P₂.coeff m) * ∏ b, nab yT ((N : ℤ) ^ 2) (F₂' q j b) (colOf m b))
    beta_reduce at hfb
    rw [hfb]
    by_cases h0 : P₁ = 0 ∨ P₂ = 0
    · rcases h0 with h0 | h0 <;> subst h0 <;> simp
    · simp only [not_or] at h0
      have hcard : Nat.card (Fin (n₁ + n₂) → LevQ Dw l) =
          Nat.card (Fin n₁ → LevQ Dw l) * Nat.card (Fin n₂ → LevQ Dw l) := by
        simp [Nat.card_fun, pow_add]
      rw [totalDegree_blockPoly h0.1 h0.2, mIdx_block, hcard]
      simp only [map_mul, Nat.cast_mul, pow_add, mul_inv, inv_one, map_one]
      ring
