-- Prove2me | solution 1 for GlobalTheory.FlagMod.LowRank.exists_flagModel_field
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:20:28.447916+00:00
-- url     : https://prove2.me/submissions/59ebf249-733b-444b-9814-0d44394a8660

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_36.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRingHomOfIsLieComb
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankEqOfExistsUniqueComb
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsOpenImmersionOfSurj
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
import Theorems.hex_a6.hex_5d.Thm_GlobalTheory_FlagMod_LowRank_exists_field
import Theorems.hex_54.hex_47.Thm_GlobalTheory_FlagMod_LowRank_nonempty_proj_id
import Theorems.hex_e5.hex_08.Thm_GlobalTheory_FlagMod_LowRank_spec_generic
import Theorems.hex_77.hex_ed.Thm_GlobalTheory_FlagMod_ev_congr
import Theorems.hex_45.hex_72.Thm_GlobalTheory_FlagMod_ev_spMap_tau
import Theorems.hex_09.hex_a1.Thm_GlobalTheory_FlagMod_exists_gChart
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_34.hex_02.Thm_GlobalTheory_FlagMod_spMap_ev_top
import Theorems.hex_a7.hex_71.Thm_GlobalTheory_FlagMod_vec_mem_eigLie
import Theorems.hex_98.hex_c7.Thm_GlobalTheory_Reg_MChart_exists_ringHom_rho
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_Reg_MChart_nonempty_lift
import Theorems.hex_d2.hex_30.Thm_GlobalTheory_Reg_finrank_chart_eig
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
section Ev
variable {Z Z' : Scheme.{0}} {S S' : Type} [CommRing S] [CommRing S']
end Ev
end GlobalTheory.FlagMod
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace Frames
variable {Z : Scheme.{0}} {π : Z ⟶ Y.X} (F : Frames Y π) {S S' : Type} [CommRing S] [CommRing S']
end Frames
end GlobalTheory.FlagMod
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace Frames
variable {Z : Scheme.{0}} {π : Z ⟶ Y.X} (F : Frames Y π) {S S' : Type} [CommRing S] [CommRing S']
end Frames
end GlobalTheory.FlagMod
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
section Ev
variable {Z Z' : Scheme.{0}} {S S' : Type} [CommRing S] [CommRing S']
end Ev
end GlobalTheory.FlagMod
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
variable {p}
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open scoped WithZero
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
section Frames
end Frames
end Formalism.L2.Pj
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
section Ev
variable {Z Z' : Scheme.{0}} {S S' : Type} [CommRing S] [CommRing S']
end Ev
end GlobalTheory.FlagMod
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
theorem str_gen [Algebra c.F S] {y : Sp S ⟶ Xo.XF c} (hy : y ≫ pullback.snd _ _ = spMap (algebraMap c.F S)) (o : O) :
    str (y ≫ Y.j) o = algebraMap c.F S (β o) := by
  rw [str_eq (g := (algebraMap c.F S).comp β) (by
    rw [Model.j, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc Y.jQ, Y.jQ_over,
      ← Category.assoc, hy, spMap_comp'])]
  rfl
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
theorem pm_gen [Algebra c.F S] (M : MChart Y) (σ : E →+* ℂ) {y : Sp S ⟶ Xo.XF c}
    (hy : y ≫ pullback.snd _ _ = spMap (algebraMap c.F S)) (h : ⊤ ≤ (y ≫ Y.j) ⁻¹ᵁ M.U) :
    (∀ cv, M.Eig (ev _ M.U h) σ cv ↔ ((pm p M σ).map (ev _ M.U h)).mulVec cv = cv) ∧
      (pm p M σ).map (ev _ M.U h) * (pm p M σ).map (ev _ M.U h) = (pm p M σ).map (ev _ M.U h) := by
  obtain ⟨ρ, hρ⟩ := GlobalTheory.Reg.MChart.exists_ringHom_rho E H Dw l Xo c O _ Y M
  obtain ⟨h1, h2⟩ := p.spec σ S M.n ((ev _ M.U h).mapMatrix.comp ρ)
  simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, hρ, ← str_gen (Y := Y) hy, ← pm_map] at h1 h2
  refine ⟨fun cv => ⟨h2 cv, fun hx b => ?_⟩, ?_⟩
  · have := congrArg (fun A => Matrix.mulVec A cv) (h1 b)
    simpa only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hx] using this
  · ext i j
    have := h2 (fun k => (pm p M σ).map (ev _ M.U h) k j) (fun b => by
      funext k
      exact congrFun (congrFun (h1 b) k) j)
    exact congrFun this i
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
variable {p}
theorem eigFrames_top (hm : ∀ σ, Dw.mult σ ≤ 1) (hc : ∀ x : Y.X, ∃ k : ECh Y p, x ∈ k.V) :
    (eigFrames p hm hc).TopEigen := by
  intro S _ _ y hy z hx k hz σ
  obtain rfl : z = y ≫ Y.j := (Category.comp_id _).symm.trans hx
  change ECh Y p at k
  have h : ⊤ ≤ (y ≫ Y.j) ⁻¹ᵁ k.M.U := (eigFrames p hm hc).inM hz hx
  ext v
  obtain ⟨cv, rfl⟩ := (vec k.M.toMChart _ h).surjective v
  refine Iff.trans ?_ ((vec_mem_eigLie _ _ h σ cv).trans (((pm_gen p k.M.toMChart σ hy h).1 cv).trans
    (k.fix_iff σ _ hz h cv))).symm
  rw [mem_initSpan]
  exact ⟨fun ⟨a, _, e⟩ => ⟨a, (vec k.M.toMChart _ h).injective
      (((eigFrames p hm hc).sum_vecAt k _ hz hx σ a).symm.trans e)⟩,
    fun ⟨a, e⟩ => ⟨a, fun j hj => absurd j.2 (not_lt.2 hj),
      ((eigFrames p hm hc).sum_vecAt k _ hz hx σ a).trans (congrArg (vec k.M.toMChart _ h) e)⟩⟩
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
section Alg
theorem idem_low {R L : Type} [CommRing R] [Field L] (φ : R →+* L) (hφ : Function.Injective φ) {n m : ℕ} (hm : m ≤ 1)
    (e : Matrix (Fin n) (Fin n) R) (he : e * e = e) (N : Submodule L (Fin n → L))
    (hN : ∀ v, v ∈ N ↔ (e.map φ).mulVec v = v) (hr : Module.finrank L N = m) :
    (∑ ix : Fin m → Fin n, ∏ i, e (ix i) (ix i) = 1) ∧
      ∀ ix : Fin m → Fin n, (∏ i, e (ix i) (ix i)) • e = e.submatrix id ix * e.submatrix ix id := by
  have hcol : ∀ k, (fun i => φ (e i k)) ∈ N := fun k => (hN _).2 (by
    funext i
    have := congrArg φ (congrFun (congrFun he i) k)
    rw [Matrix.mul_apply, map_sum] at this
    simpa [Matrix.mulVec, dotProduct] using this)
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · have hb : N = ⊥ := Submodule.finrank_eq_zero.1 hr
    refine ⟨by simp, fun ix => ?_⟩
    ext i k
    have := hcol k
    rw [hb, Submodule.mem_bot] at this
    have h0 : e i k = 0 := hφ (by rw [map_zero]; exact congrFun this i)
    simp [Matrix.mul_apply, h0]
  · obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hr
    choose a ha using fun k => hv ⟨_, hcol k⟩
    have hE : ∀ i k, φ (e i k) = a k * v.1 i := fun i k => (congrFun (congrArg Subtype.val (ha k)) i).symm
    constructor
    · apply hφ
      obtain ⟨i, hi⟩ : ∃ i, v.1 i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv0 (Subtype.ext (funext h))
      have h1 := congrFun ((hN _).1 v.2) i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hE] at h1
      rw [map_sum, map_one, ← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
      simp only [Fin.prod_univ_one, Equiv.funUnique_symm_apply, uniqueElim_const, hE]
      apply mul_right_cancel₀ hi
      rw [_root_.one_mul, Finset.sum_mul]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => by ring) h1
    · intro ix
      ext i k
      apply hφ
      simp only [Fin.prod_univ_one, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.submatrix_apply, id, map_mul, hE]
      ring
end Alg
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
theorem pm_low (hm : ∀ σ, Dw.mult σ ≤ 1) (hg : GenIn Y) (M : MChart Y) (σ : E →+* ℂ) :
    pm p M σ * pm p M σ = pm p M σ ∧
    (∑ ix : Fin (Dw.mult σ) → Fin M.n, ∏ i, pm p M σ (ix i) (ix i) = 1) ∧
      ∀ ix : Fin (Dw.mult σ) → Fin M.n, (∏ i, pm p M σ (ix i) (ix i)) • pm p M σ =
        (pm p M σ).submatrix id ix * (pm p M σ).submatrix ix id := by
  obtain ⟨L, _, _, y, h, hy, hi⟩ := hg M
  obtain ⟨h1, h2⟩ := pm_gen p M σ hy h
  have he : pm p M σ * pm p M σ = pm p M σ := Matrix.map_injective hi (Matrix.map_mul.trans h2)
  obtain ⟨Λ⟩ := MChart.nonempty_lift E H Dw l Xo c O β Y M L (ev _ M.U h) y hy (spMap_ev _ M.hU h).symm
  let N : Submodule L (Fin M.n → L) := Module.End.eigenspace ((pm p M σ).map (ev _ M.U h)).mulVecLin 1
  have hN : ∀ v, v ∈ N ↔ ((pm p M σ).map (ev _ M.U h)).mulVec v = v := fun v =>
    Module.End.mem_eigenspace_iff.trans (by rw [one_smul]; rfl)
  exact ⟨he, idem_low _ hi (hm σ) _ he N hN
    (finrank_chart_eig E H Dw l Xo c O β Y M L _ _ Λ σ N fun v => (hN v).trans (h1 v).symm)⟩
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
theorem exists_eCh (hm : ∀ σ, Dw.mult σ ≤ 1) (hg : GenIn Y) (M : GChart Y) (x : Y.X) (hx : x ∈ M.U) :
    ∃ k : ECh Y p, x ∈ k.V := by
  classical
  have ex : ∀ σ, ∃ ix : Fin (Dw.mult σ) → Fin M.n,
      Y.X.evaluation M.U x hx (∏ i, pm p M.toMChart σ (ix i) (ix i)) ≠ 0 := fun σ => by
    by_contra h
    push Not at h
    have := congrArg (Y.X.evaluation M.U x hx) (pm_low p hm hg M.toMChart σ).2.1
    rw [map_sum, map_one, Finset.sum_eq_zero fun ix _ => h ix] at this
    exact zero_ne_one this
  choose ix hix using ex
  let d := fun σ => ∏ i, pm p M.toMChart σ (ix σ i) (ix σ i)
  let r := resG Y.X (Y.X.basicOpen_le (∏ σ, d σ))
  have hu : ∀ σ, IsUnit (r (d σ)) := fun σ =>
    isUnit_of_dvd_unit (map_dvd r (Finset.dvd_prod_of_mem d (Finset.mem_univ σ)))
      (RingedSpace.isUnit_res_basicOpen Y.X.toRingedSpace _)
  refine ⟨⟨M, Y.X.basicOpen (∏ σ, d σ), Y.X.basicOpen_le _,
    fun σ => ((pm p M.toMChart σ).submatrix id (ix σ)).map r,
    fun σ => (hu σ).unit⁻¹.val • ((pm p M.toMChart σ).submatrix (ix σ) id).map r, fun σ => ?_, fun σ => ?_⟩, ?_⟩
  · rw [Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      (pm_low p hm hg M.toMChart σ).1]
    have : Subsingleton (Fin (Dw.mult σ)) := Fin.subsingleton_iff_le_one.2 (hm σ)
    ext i j
    obtain rfl := Subsingleton.elim i j
    have hd : d σ = pm p M.toMChart σ (ix σ i) (ix σ i) := Fintype.prod_subsingleton _ i
    rw [Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply, Matrix.submatrix_apply, ← hd]
    exact (hu σ).val_inv_mul
  · rw [Matrix.mul_smul, ← Matrix.map_mul, ← (pm_low p hm hg M.toMChart σ).2.2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    rw [← _root_.mul_assoc, (hu σ).val_inv_mul, _root_.one_mul]
  · refine (Y.X.evaluation_ne_zero_iff_mem_basicOpen x hx _).1 ?_
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun σ _ => hix σ
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Frames
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
variable {p}
theorem exists_flagModel [IsNoetherianRing O] (p : Proj β) (hp : Dw.p ≤ 1) (hq : Dw.q ≤ 1) (hg : GenIn Y)
    (hP : PushInvertible Y.t.G Y.t.PP.L) : ∃ X : FlagModel Y, X.YY = Y.X := by
  have hm : ∀ σ, Dw.mult σ ≤ 1 := fun σ => by unfold Datum.mult; split_ifs <;> assumption
  have hc : ∀ x : Y.X, ∃ k : ECh Y p, x ∈ k.V := fun x =>
    (exists_gChart hP x).elim fun M hM => exists_eCh p hm hg M x hM
  exact ⟨ofFrames hm _ (eigFrames_top hm hc), rfl⟩
end Frames
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
section Ev
variable {Z Z' : Scheme.{0}} {S S' : Type} [CommRing S] [CommRing S']
end Ev
end GlobalTheory.FlagMod
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Gen
theorem genIn_of {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
    (h : ∀ (M : MChart Y) (L : Type) [Field L] (f : Γ(Y.X, M.U) →+* L), Function.Injective f →
      ∃ (_ : Algebra c.F L) (y : Sp L ⟶ Xo.XF c),
      y ≫ pullback.snd _ _ = spMap (algebraMap c.F L) ∧ y ≫ Y.j = spMap f ≫ tau M.hU) :
    GenIn Y := fun M => by
  have := M.dom
  obtain ⟨L, _, f, hf⟩ := exists_field Γ(Y.X, M.U)
  obtain ⟨A, y, h1, h2⟩ := h M L f hf
  have hU : ⊤ ≤ (y ≫ Y.j) ⁻¹ᵁ M.U := h2 ▸ le_preimage_comp _ (tau_le M.hU le_rfl)
  refine ⟨L, inferInstance, A, y, hU, h1, ?_⟩
  rw [ev_congr h2 _ _ (h2 ▸ hU), ev_spMap_tau]
  exact hf
end Gen
end GlobalTheory.FlagMod.LowRank
end
end
section
noncomputable section
namespace GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Gen
theorem genIn_id (Y : Model Xo c (RingHom.id c.F)) : GenIn Y := genIn_of fun M L _ f hi => by
  have := M.dom
  have := Y.jQ_open
  have : IsIso (spMap (RingHom.id c.F)) := by
    rw [show spMap (RingHom.id c.F) = 𝟙 _ from Spec.map_id _]; infer_instance
  have : IsOpenImmersion Y.j := by unfold Model.j; infer_instance
  have hd : Dense (Set.range Y.j) := by
    have := (pullback.fst Y.s (spMap (RingHom.id c.F))).homeomorph.surjective.denseRange.comp Y.jQ_dense
      (pullback.fst Y.s (spMap (RingHom.id c.F))).homeomorph.continuous
    refine this.mono ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨t, Scheme.Hom.comp_apply _ _ _⟩
  let z : Sp L ⟶ Y.X := spMap f ≫ tau M.hU
  have hr : Set.range z ⊆ Set.range Y.j := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hd.inter_open_nonempty (Set.range (tau M.hU))
      M.hU.fromSpec.isOpenEmbedding.isOpen_range ⟨_, (⊥ : PrimeSpectrum Γ(Y.X, M.U)), rfl⟩
    have hs : spMap f q ⤳ t := spec_generic f hi q t
    rw [Scheme.Hom.comp_apply]
    exact (hs.map (tau M.hU).continuous).mem_open Y.j.isOpenEmbedding.isOpen_range ht
  let A : Algebra c.F L := (str z).toAlgebra
  refine ⟨A, IsOpenImmersion.lift Y.j z hr, ?_, IsOpenImmersion.lift_fac _ _ _⟩
  have e : Y.j ≫ Y.s = pullback.snd _ _ := by
    rw [Model.j, Category.assoc, pullback.condition, ← Category.assoc, Y.jQ_over,
      show spMap (RingHom.id c.F) = 𝟙 _ from Spec.map_id _, Category.comp_id]
  rw [← e, ← Category.assoc, IsOpenImmersion.lift_fac]
  exact (spMap_ev_top _).symm
end Gen
end GlobalTheory.FlagMod.LowRank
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
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution (Y : Model Xo c (RingHom.id c.F)) (hp : Dw.p ≤ 1) (hq : Dw.q ≤ 1)
    (hP : PushInvertible Y.t.G Y.t.PP.L) : ∃ X : FlagModel Y, X.YY = Y.X := by
  exact nonempty_proj_id.elim fun p => exists_flagModel p hp hq (genIn_id Y) hP
