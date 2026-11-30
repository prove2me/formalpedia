-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.lim_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:50:11.248682+00:00
-- url     : https://prove2.me/submissions/50228199-1117-4676-92a9-884fedd45145

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
import Theorems.hex_58.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_mk_eq_iff
import Theorems.hex_5b.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_tt_eq_iff
import Theorems.hex_55.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_psJet_eq
import Theorems.hex_a2.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_psJet_subst
import Theorems.hex_6e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_psJet_mul
import Theorems.hex_6f.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_ev_pts
import Theorems.hex_df.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_unique
import Theorems.hex_7b.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_exists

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
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.TL
namespace ReciprocityTheory.ChartRestriction.G.Pdiv.TL
theorem _root_.solution : LimSt := by
  intro O _ p _ d F U hd hN hK hZ hM

  set π : ∀ n : ℕ, O →+* O ⧸ Ideal.span {(p : O) ^ (n + 1)} :=
    fun n => Ideal.Quotient.mk (Ideal.span {(p : O) ^ (n + 1)}) with hπ

  choose P hP using fun n k => Ideal.Quotient.mk_surjective (U n k)
  let c : ∀ n : ℕ, (Fin 1 × Fin d →₀ ℕ) → O ⧸ Ideal.span {(p : O) ^ (n + 1)} :=
    fun n μ => (P n μ.degree).coeff μ
  have hck : ∀ n μ k, μ.degree ≤ k → (P n k).coeff μ = c n μ := by
    intro n μ k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih]
      have h1 : (Ideal.Quotient.mk _ (P n k) : JetR _ (Fin 1 × Fin d) k) =
          Ideal.Quotient.mk _ (P n (k + 1)) := by
        rw [hP, ← hK n k, ← hP]
        rfl
      exact ((limJ_mk_eq_iff k _ _).1 h1 μ (by omega)).symm
  have hcn : ∀ n μ, redQ p n (c (n + 1) μ) = c n μ := by
    intro n μ
    have h1 : (Ideal.Quotient.mk _ (MvPolynomial.map (redQ p n) (P (n + 1) μ.degree)) :
        JetR _ (Fin 1 × Fin d) μ.degree) = Ideal.Quotient.mk _ (P n μ.degree) := by
      rw [hP n, ← hN n, ← hP]
      rfl
    have h2 := (limJ_mk_eq_iff _ _ _).1 h1 μ (by omega)
    rw [MvPolynomial.coeff_map] at h2
    exact h2
  choose a ha using fun μ => limJ_exists p (fun n => c n μ) (fun n => hcn n μ)
  let u : PS O 1 d := fun μ => a μ
  have hu : ∀ μ, coeff μ u = a μ := fun μ => rfl
  have hJ : ∀ n k, psJet k (MvPowerSeries.map (π n) u) = U n k := by
    intro n k
    rw [limJ_psJet_eq Nat.one_pos hd, ← hP n k, truncTotalAlgHom_apply, limJ_mk_eq_iff]
    intro μ hμ
    rw [coeff_truncTotal _ hμ, coeff_map, hu, ha μ n, hck n μ k (by omega)]
  refine ⟨u, ⟨?_, ?_⟩, hJ⟩
  ·
    rw [← coeff_zero_eq_constantCoeff_apply, hu]
    apply limJ_unique p
    intro n
    rw [ha 0 n, map_one]
    have h1 : (Ideal.Quotient.mk _ (P n 0) : JetR _ (Fin 1 × Fin d) 0) = Ideal.Quotient.mk _ 1 := by
      rw [map_one, ← hZ n 0, ← hP n 0]
      rfl
    have h2 := (limJ_mk_eq_iff 0 _ _).1 h1 0 (by simp)
    rw [MvPolynomial.coeff_zero_one] at h2
    exact h2
  ·
    have hadd : addOf F.F (pt O (n := 2) d 0) (pt O d 1) = F.F :=
      funext fun i => limJ_ev_pts (F.F i)
    have hbL : ∀ q : Fin 1 × Fin d,
        (![addOf F.F (pt O (n := 2) d 0) (pt O d 1)] : Fin 1 → Pt O 2 d) q.1 q.2 = F.F q.2 := by
      intro q
      rw [Fin.fin_one_eq_zero q.1, hadd]
      rfl
    have hbLc : ∀ q : Fin 1 × Fin d,
        constantCoeff ((![addOf F.F (pt O (n := 2) d 0) (pt O d 1)] : Fin 1 → Pt O 2 d) q.1 q.2) = 0 := by
      intro q; rw [hbL]; exact F.const _
    have hbP : ∀ (i : Fin 2) (q : Fin 1 × Fin d),
        (![pt O (n := 2) d i] : Fin 1 → Pt O 2 d) q.1 q.2 = X (i, q.2) := by
      intro i q
      rw [Fin.fin_one_eq_zero q.1]
      rfl
    have hbPc : ∀ (i : Fin 2) (q : Fin 1 × Fin d),
        constantCoeff ((![pt O (n := 2) d i] : Fin 1 → Pt O 2 d) q.1 q.2) = 0 := by
      intro i q; rw [hbP]; simp
    ext ν
    apply limJ_unique p
    intro n
    rw [← coeff_map, ← coeff_map]
    refine (limJ_tt_eq_iff ν.degree _ _).1 ?_ ν (by omega)
    rw [← limJ_psJet_eq (by omega) hd, ← limJ_psJet_eq (by omega) hd]
    unfold ev
    rw [map_mul, map_subst (hasSubst_of_constantCoeff_zero hbLc), map_subst (hasSubst_of_constantCoeff_zero (hbPc 0)),
      map_subst (hasSubst_of_constantCoeff_zero (hbPc 1)), limJ_psJet_mul (by omega) hd]
    rw [limJ_psJet_subst (by omega) hd _ _ (fun q => by rw [hbL]; exact Fmod_const p F n q.2) (Fmod p F n) (Fmod_const p F n)
        (fun q => by rw [hbL]; rfl),
      limJ_psJet_subst (by omega) hd _ _ (fun q => by rw [hbP, map_X]; simp) (fun j => (MvPowerSeries.X ((0 : Fin 2), j) : PS _ 2 d))
        (fun j => by simp) (fun q => by rw [hbP, map_X]),
      limJ_psJet_subst (by omega) hd _ _ (fun q => by rw [hbP, map_X]; simp) (fun j => (MvPowerSeries.X ((1 : Fin 2), j) : PS _ 2 d))
        (fun j => by simp) (fun q => by rw [hbP, map_X]), hJ]
    exact hM n ν.degree
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
