-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.small_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:02:35.12143+00:00
-- url     : https://prove2.me/submissions/ebc9225b-0e86-4be4-b836-7959be81e56d

import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalAnisotropicPairPlaneMatricesFacts
import Definitions.hex_66.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatAnn
import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
import Mathlib
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_e7.hex_a4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NonZero
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Theorems.hex_6b.hex_6d.Thm_GlobalTheory_ThK_Dbl_split_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
private theorem portHelperd13dff336232 {χ χ' : Chr F E} (h : IsHecke F E χ) (h' : IsHecke F E χ') : IsHecke F E (χ / χ') := ⟨h.1.div' h'.1, fun x => by rw [MonoidHom.div_apply, h.2, h'.2, div_one]⟩
end GlobalTheory.ThK.Dbl
end
end


section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
private theorem portHelper429003ca05db {K : Subgroup (AF F)ˣ} {χ χ' : Chr F E} {m n k : ℕ} (h : ResEtaPow K χ m) (h' : ResEtaPow K χ' n)
    (e : k = m + n) : ResEtaPow K (χ / χ') k := fun x => by
  rw [MonoidHom.div_apply, Circle.coe_div, h, h', e]
  split_ifs
  · simp
  · rw [pow_add, div_eq_mul_inv, ← inv_pow, inv_neg, inv_one]
end GlobalTheory.ThK.Dbl
end
end


section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
private theorem portHelper889d8209d381 (h : IsTriple B G X om om') :
    IsPair B G.M' X.α (X.α / X.β) om' G.q (a' - G.q) (a + a' - (G.p + G.q)) (G.p + G.q) := ⟨h.base, h.geo.hV', h.geo.hW, h.geo.hM', h.chars.heckeα, GlobalTheory.ThK.Dbl.portHelperd13dff336232 h.chars.heckeα h.chars.heckeβ, h.chars.resα,
    GlobalTheory.ThK.Dbl.portHelper429003ca05db h.chars.resα h.chars.resβ (add_comm _ _), h.weil'⟩
end GlobalTheory.ThK.Dbl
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem solution (hB : NonZeroBot) (hT : TowerA) (hE : EvZero) (hC : CTSmallZero) (hS : SchToPol) (hP : PolSch) (hL : LeviEx)
    (hZ : SplitEx) (p : ℕ) :
    ∀ (a : ℕ) (G : Geo σ a a') (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → G.p = p → G.q = 0 →
      ∃ Φ ∈ PolData B G.M', G.M'.I om' Φ ≠ 0 := by
  induction p with
  | zero => exact fun a G om om' h hp hq => (hB F E σ B a a' G X om om' h hp hq).2
  | succ p ih =>
    intro a G om om' h hp hq
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by have := h.geo.aBig; have := h.geo.lt; omega⟩
    obtain ⟨V, V', W, h', G₁, H, H', c, om₁, om₁', h₁⟩ := hT F E σ B b a' G X om om' h hq (by omega)
    obtain ⟨Φ₁, p1, n1⟩ := ih b G₁ om₁ om₁' h₁ (by have : G₁.p + 1 = G.p := c.ep; omega) c.q1
    obtain ⟨⟨e, he⟩, he'⟩ := hE F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (GlobalTheory.ThK.Dbl.portHelper889d8209d381 h') _ G₁.V' G₁.W H' _ _ G₁.M' c.eV c.hH' h₁.geo.hM'
    obtain ⟨Φ, p2, rfl⟩ := Submodule.mem_map.1 ((he' e he).ge p1)
    obtain ⟨C, hC0, hc⟩ := hC F E σ B b a' _ G₁ H H' c e he
    by_contra hn
    push Not at hn
    have z : G.M'.I om' Φ = 0 := hS F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (GlobalTheory.ThK.Dbl.portHelper889d8209d381 h) (by omega) hn Φ
      (hP F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (GlobalTheory.ThK.Dbl.portHelper889d8209d381 h') Φ p2)
    refine n1 (funext fun g => ?_)
    obtain ⟨m, hm⟩ := hL F E σ B _ _ _ _ H' _ _ _ _ h.base h'.geo.hW c.hH' g
    obtain ⟨fa, s1, s2⟩ := hc X om om' om₁ om₁' h' h₁ Φ p2
    have s3 : Split2 G₁.W H' X (G.M'.I om' Φ) fa 0 := s1
    rw [z] at s3
    have i0 : (reG G V V' W).M.I om 0 = 0 := funext fun x => by simp [Model.I, theta, thetaSum]
    have fz : fa = 0 := congrArg Prod.fst (((hZ F E σ B _ _ (reG G V V' W) X om om' h' _ G₁.W H' _ _ c.hH').1 0 (zero_mem _)).unique
      (y₁ := (fa, 0)) (y₂ := (0, 0)) (by rw [i0]; exact s3) (by rw [i0]; exact split_zero _ _ _))
    have := s2 g m hm 1
    have o : om' (1, 1) Φ = Φ := DFunLike.congr_fun (map_one om') Φ
    erw [fz, o] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hC0
