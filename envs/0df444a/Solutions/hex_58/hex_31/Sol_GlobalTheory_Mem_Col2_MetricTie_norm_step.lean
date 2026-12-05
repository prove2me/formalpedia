-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.MetricTie.norm_step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:25:38.72883+00:00
-- url     : https://prove2.me/submissions/184e7b93-cdeb-463e-a04e-f60b2f255dbe

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Theorems.hex_26.hex_c4.Thm_Formalism_L2_Col_evFr_injective
import Theorems.hex_17.hex_f2.Thm_Formalism_L2_Col_nfAll_blockAct
import Theorems.hex_f4.hex_35.Thm_Formalism_L2_Col_norm_deFr
import Theorems.hex_7b.hex_83.Thm_GlobalTheory_Mem_Col2_MetricTie_fnOf_congr
import Theorems.hex_8d.hex_3a.Thm_GlobalTheory_Mem_Col2_MetricTie_majAt_step
import Theorems.hex_ca.hex_5a.Thm_GlobalTheory_Mem_Col2_MetricTie_unitary_of_isON

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MetricTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.DivisionValues Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
theorem solution (S : GStep E K n) (hF : FOk emb σ) (hS : S.Ok) (h : (S.fam emb lam).Ok) [Fintype S.Cl]
    {lam' : ι → DomWeight n} (hl : nfAll lam = nfAll lam') {sh : ι → ℤ} (hsh : sh = shiftOf lam)
    {G G' : ι → Matrix (Fin n) (Fin n) ℂ} (hG' : ∀ τ, G' τ = 1) (eY : Fr emb σ n → Frames G) (hY : ∀ y, (eY y).1 = y.1)
    (s : K →+* ℂ) (x : (S.hlat emb lam h).V) (Pc : S.Cl → MvPolynomial (ι × Fin n × Fin n) K)
    (hP : ∀ c z, S.embF emb σ lam h x c z = fnOf G sh 1 (MvPolynomial.map σ (Pc c)) (eY z))
    (o : Frames G') (ho : o.IsON) :
    (Formalism.HermitianLatticesTheory.majAt (S.hlat emb lam h).b (S.hlat emb lam h).X (InfinitePlace.mk s) x x).re =
      ∑ c : S.Cl, (((Nat.card (S.Stab c) : ℕ) : ℂ)⁻¹).re * (∏ τ, ‖(o.1 τ).det‖ ^ (2 * sh τ)) *
        (nfAll lam' (subP o.1 (MvPolynomial.map s (Pc c))) (subP o.1 (MvPolynomial.map s (Pc c)))).re := by
  subst hsh
  rw [majAt_step emb σ lam S hF hS h s x]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : (x.1 c).1 = Pc c := by
    refine evFr_injective (Gr emb σ n) (shiftOf lam) σ (fr0 emb σ n) (funext fun z => ?_)
    exact (hP c z).trans (fnOf_congr _ _ _ z (eY z) (hY z))
  have hd : ∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf lam τ) = 1 := Finset.prod_eq_one fun τ _ => by
    have h1 : ‖(o.1 τ).det‖ = 1 := norm_deFr o ho τ (by rw [hG']; simp)
    rw [h1, _root_.one_zpow]
  have hu := nfAll_blockAct lam' o.1 (fun τ => mul_eq_one_comm.mp (unitary_of_isON hG' o ho τ))
    (MvPolynomial.map s (Pc c)) (MvPolynomial.map s (Pc c))
  rw [hd, mul_one, e, hl, ← hu]
  rfl
