-- Prove2me | solution 1 for P2M_GlobalTheory_T_det_aeval_eq_prod_aroots_charpoly__6ddea5816e3e
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T07:39:13.040665+00:00
-- url     : https://prove2.me/submissions/3b3262af-7f27-4107-975a-5fd98ad25254

import Mathlib
set_option maxHeartbeats 400000

open Polynomial

namespace P2MDetAeval

theorem det_aeval_roots {Ω : Type} [Field Ω] [IsAlgClosed Ω] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) Ω) (G : Polynomial Ω) :
    (aeval N G).det = (N.charpoly.roots.map fun a => G.eval a).prod := by
  classical
  set p := N.charpoly with hp
  have hpm : p.Monic := N.charpoly_monic
  have hpr : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hpn : p.natDegree = n := by
    rw [hp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcard : Multiset.card p.roots = n := hpr.trans hpn
  have hpf : (p.roots.map fun a => X - C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpm hpr
  have hGf : C G.leadingCoeff * (G.roots.map fun a => X - C a).prod = G :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hpe : ∀ r : Ω, p.eval r = (p.roots.map fun b => r - b).prod := by
    intro r
    calc p.eval r = eval r (p.roots.map fun a => X - C a).prod := by rw [hpf]
      _ = _ := by simp [eval_multiset_prod, Multiset.map_map]
  have hdet : ∀ r : Ω, (N - algebraMap Ω (Matrix (Fin n) (Fin n) Ω) r).det
      = (p.roots.map fun b => b - r).prod := by
    intro r
    have hs : algebraMap Ω (Matrix (Fin n) (Fin n) Ω) r = Matrix.scalar (Fin n) r := by
      rw [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
      rfl
    have h1 : (Matrix.scalar (Fin n) r - N).det = (p.roots.map fun b => r - b).prod := by
      rw [← Matrix.eval_charpoly]
      exact hpe r
    have h2 : N - algebraMap Ω (Matrix (Fin n) (Fin n) Ω) r
        = -(Matrix.scalar (Fin n) r - N) := by
      rw [hs]; abel
    rw [h2, Matrix.det_neg, h1, Fintype.card_fin]
    have := Multiset.prod_map_neg (p.roots.map fun b => r - b)
    rw [Multiset.card_map, hcard, Multiset.map_map] at this
    rw [← this]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    simp
  have hGeval : ∀ b : Ω, G.eval b = G.leadingCoeff * (G.roots.map fun r => b - r).prod := by
    intro b
    calc G.eval b = eval b (C G.leadingCoeff * (G.roots.map fun a => X - C a).prod) := by
          rw [hGf]
      _ = _ := by simp [eval_multiset_prod, Multiset.map_map]
  have key : ∀ s : Multiset Ω, (aeval N (s.map fun a => X - C a).prod).det
      = (s.map fun r => (p.roots.map fun b => b - r).prod).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, ih, Multiset.map_cons,
        Multiset.prod_cons, map_sub, aeval_X, aeval_C, hdet a]
  have hL : (aeval N G).det = G.leadingCoeff ^ n *
      (G.roots.map fun r => (p.roots.map fun b => b - r).prod).prod := by
    conv_lhs => rw [← hGf]
    rw [map_mul, Matrix.det_mul, aeval_C, key]
    simp [Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal]
  rw [hL]
  have hR : (p.roots.map fun b => G.eval b).prod
      = G.leadingCoeff ^ n * (p.roots.map fun b => (G.roots.map fun r => b - r).prod).prod := by
    simp_rw [hGeval]
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
  rw [hR, Multiset.prod_map_prod_map]

theorem main {k Ω V : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [AddCommGroup V]
    [Module k V] [Module.Finite k V] (φ : V →ₗ[k] V) (F : Polynomial k) :
    algebraMap k Ω (LinearMap.det (Polynomial.aeval φ F))
      = ((φ.charpoly.aroots Ω).map (fun a => Polynomial.aeval a F)).prod := by
  classical
  let b := Module.finBasis k V
  set n := Module.finrank k V with hn
  let M : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix b b φ
  have h1 : LinearMap.toMatrix b b (aeval φ F) = aeval M F := by
    have := aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b).toAlgHom φ F
    exact this.symm
  have h2 : LinearMap.det (aeval φ F) = (aeval M F).det := by
    rw [← h1, LinearMap.det_toMatrix]
  have hmap : (aeval M F).map (algebraMap k Ω)
      = aeval (M.map (algebraMap k Ω)) (F.map (algebraMap k Ω)) := by
    have hh := Polynomial.hom_eval₂ F (algebraMap k (Matrix (Fin n) (Fin n) k))
      (RingHom.mapMatrix (algebraMap k Ω)) M
    have hc : (RingHom.mapMatrix (algebraMap k Ω)).comp (algebraMap k (Matrix (Fin n) (Fin n) k))
        = (algebraMap Ω (Matrix (Fin n) (Fin n) Ω)).comp (algebraMap k Ω) := by
      ext a i j
      by_cases h : i = j <;> simp [Matrix.algebraMap_eq_diagonal, h]
    rw [hc] at hh
    rw [aeval_def, aeval_def, eval₂_map]
    exact hh
  have hcp : (M.map (algebraMap k Ω)).charpoly = φ.charpoly.map (algebraMap k Ω) := by
    rw [Matrix.charpoly_map]
    congr 1
    exact LinearMap.charpoly_toMatrix φ b
  have hroots : φ.charpoly.aroots Ω = (M.map (algebraMap k Ω)).charpoly.roots := by
    rw [hcp]
  rw [h2, RingHom.map_det]
  have e1 : (algebraMap k Ω).mapMatrix (aeval M F) = (aeval M F).map (algebraMap k Ω) := rfl
  rw [e1, hmap, det_aeval_roots, hroots]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  rw [aeval_def, eval₂_eq_eval_map]

end P2MDetAeval

theorem solution : ∀ (k Ω V : Type) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [AddCommGroup V] [Module k V] [Module.Finite k V] (φ : V →ₗ[k] V) (F : Polynomial k), algebraMap k Ω (LinearMap.det (Polynomial.aeval φ F)) = ((φ.charpoly.aroots Ω).map (fun a => Polynomial.aeval a F)).prod :=
  fun _ _ _ _ _ _ _ _ _ _ φ F => P2MDetAeval.main φ F
