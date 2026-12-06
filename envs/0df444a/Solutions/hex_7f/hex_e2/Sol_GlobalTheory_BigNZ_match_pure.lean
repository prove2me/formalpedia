-- Prove2me | solution 1 for GlobalTheory.BigNZ.match_pure
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:44:58.541517+00:00
-- url     : https://prove2.me/submissions/51704dfb-b42e-4bd0-8996-4ece3dfb76db

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_87.hex_99.Thm_GlobalTheory_BigNZ_Fam_sb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigNZ
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
theorem solution (hT : IsTriple B G X om om') {f f' φ φ'} (hf : f ∈ G.M.Pol B.ψ B.emb) (hf' : f' ∈ G.M'.Pol B.ψ B.emb)
    (h : Fam G.M φ) (h' : Fam G.M' φ') (h1 : φ' B.v₁ ∈ G.M'.SoLoc B.ψ B.τ₁) (e : R.p f = R.p' f')
    (e' : ∀ v, Rf.p v (φ v) = Rf.p' v (φ' v)) :
    Match B G X R Rf (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f' φ') := by
  have hS : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f' φ' ∈ G.M'.So B.ψ B.τ₁ := Submodule.subset_span ⟨f', φ', h'.1, h'.2, h1, rfl⟩
  have hfin := eventually_cofinite.1 (h.2.and h'.2)
  refine ⟨hS, 1, 1, fun _ => finPartFn φ, fun _ => f, fun _ _ => f, fun _ => finPartFn φ', fun _ => f', fun _ _ => f',
    fun _ => ⟨h.sb hT.geo.hM, tendsto_const_nhds⟩, fun _ => ⟨h'.sb hT.geo.hM', tendsto_const_nhds⟩,
    by rw [Fin.sum_univ_one]; rfl, by rw [Fin.sum_univ_one]; rfl, fun _ => ⟨by rw [Fin.sum_univ_one]; exact hS, ?_⟩⟩
  have hv : ∀ v, v ∉ X.T ∪ hfin.toFinset → φ v = G.M.vac v ∧ φ' v = G.M'.vac v := fun v hv => by
    by_contra hc
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 hc))
  refine ⟨X.T ∪ hfin.toFinset, Finset.subset_union_left, 1, 1, fun _ => f, fun _ => φ, fun _ => f', fun _ => φ',
    fun _ => ⟨hf, h.1, fun v h => (hv v h).1⟩, fun _ => ⟨hf', h'.1, fun v h => (hv v h).2⟩, rfl, rfl, ?_⟩
  simp only [Fin.sum_univ_one, e, e']
