-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.etaKill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:56.38661+00:00
-- url     : https://prove2.me/submissions/714987a4-a48d-4f45-a08d-df3f7121d0b8

import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_53.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isReduced_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} (Xo : Moduli D l)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (a : D.La) (r : 𝓞 E) (hr : r ∈ l.Mb) : Xo.univ.eta a ≫ Xo.univ.t.act.act r = 1 := by
  have := Xo.smooth
  have : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim _
  have : IsReduced Xo.X := isReduced_of_smooth Xo.s
  have := Xo.univ.proper
  have : IsReduced (𝟙_ (Over Xo.X)).left := ‹IsReduced Xo.X›
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (show (1 : 𝓞 E) ∈ l.Mb ⊔ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) from
    l.coprime ▸ Submodule.mem_top)
  have ea : Xo.univ.eta a = Xo.univ.eta (v • a) := by
    conv_lhs => rw [← one_smul (𝓞 E) a, ← huv, add_smul, Xo.univ.eta_add,
      Xo.univ.eta_ker _ (Submodule.smul_mem_smul hu Submodule.mem_top), _root_.one_mul]
  obtain ⟨q, hq⟩ : ∃ q : 𝓞 E, r * v = q * l.M := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (l.prod ▸ Ideal.mul_mem_mul hr hv)
    exact ⟨q, hq.symm⟩
  refine Over.OverMorphism.ext (ext_of_fromSpecResidueField_eq _ _ Xo.univ.t.G.hom Set.univ dense_univ (fun x _ => ?_)
    ((Over.w _).trans (Over.w _).symm))
  let k := AlgebraicClosure (Xo.X.residueField x)
  let i : Sp k ⟶ Spec (Xo.X.residueField x) := Spec.map (CommRingCat.ofHom (algebraMap (Xo.X.residueField x) k))
  have : Flat i := (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  have : Surjective i := ⟨fun z => ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
  have : Epi i := Flat.epi_of_flat_of_surjective _
  obtain ⟨-, I, -, -, hη⟩ := Xo.univ.geom k (i ≫ Xo.X.fromSpecResidueField x)
    (Spec.preimage ((i ≫ Xo.X.fromSpecResidueField x) ≫ Xo.s)).hom (Spec.map_preimage _).symm
  have e : (toUnit (Over.mk (i ≫ Xo.X.fromSpecResidueField x)) ≫ Xo.univ.eta a) ≫ Xo.univ.t.act.act r = 1 := by
    rw [ea, hη _ (Submodule.smul_mem_smul hv Submodule.mem_top), ← I.lin, smul_smul, hq]
    exact (I.ker _ (by have := l.three_le; omega) _).2 ⟨q • a, by rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]⟩
  rw [← cancel_epi i, ← Category.assoc, ← Category.assoc]
  exact (congrArg (fun q => q.left) ((Category.assoc _ _ _).symm.trans (e.trans (MonObj.comp_one (toUnit _)).symm)))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
