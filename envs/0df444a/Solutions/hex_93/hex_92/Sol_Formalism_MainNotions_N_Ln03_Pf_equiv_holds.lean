-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.equiv_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:54:22.859879+00:00
-- url     : https://prove2.me/submissions/845baea3-06bb-49a1-8c79-46f2f1433681

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_41.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvEquiv
import Theorems.hex_f1.hex_03.Thm_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv_grdB_mul
import Theorems.hex_82.hex_a2.Thm_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv_grdB_one
import Theorems.hex_b9.hex_c7.Thm_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv_cancel
import Theorems.hex_a1.hex_1c.Thm_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv_grd_expN
import Theorems.hex_45.hex_5a.Thm_Formalism_ExponentWindows_G_graded_semilinear_holds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
variable {T : LocLat G Qp LL O} {c : ZMod n}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {C : Coord W (baseIdOf hR) T} {ell : ℕ} {Λ κ : PowerSeries O} {r : ℕ}
    {lam : Fin r → Dc W T c} (Hy : LvHyp Lb hR uZ ιZ C c ell Λ κ lam) (j M g η : ℕ)
    (kind : ℕ → Kind) (b : ℕ → ℕ) (hT : IsCrys PD T.ρ)
    (levB_Γ : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ (g : W.Gam) (i : ZMod n) (ζ ζ' : LL)
      (m a : ℕ), IsPrimitiveRoot ζ (PD.p ^ m) →
      (m : WithTop ℚ) ≤ v (algebraMap O LL (W.χΓ g : O) - (a : LL)) →
      ζ' = ζ ^ a → ∀ (x : ↥(W.N T)) (hx : W.γD T g (x : W.DD T) ∈ W.N T) (k : ℤ),
      Lb.levB T i ζ ⟨W.γD T g (x : W.DD T), hx⟩ k =
        (algebraMap O LL (W.χΓ g : O)) ^ k • Lb.levB T i ζ' x k)
    (hs1 : W.s = 1) (hl : 5 ≤ PD.p)
    (huZ : ∀ k : ℕ, (k : WithTop ℚ) ≤
      v (algebraMap O LL (W.χΓ W.gam : O) - ((PadicInt.toZModPow k (uZ : ℤ_[PD.p])).val : LL))) :
    (lvData Hy ((baseIdOf hR).Bs.ff' ell j M g) kind b η).Equiv := by
  have hK : W.gamK = W.gam := W.gamK_eq_one hs1 (by omega)
  intro s _ w hw hγ
  show locM Lb C Hy.delta ell Λ κ Hy.kap Hy.expSemi Hy.locInv ⟨(latOf C).γ c w, hγ⟩ =
    gEL Hy (locM Lb C Hy.delta ell Λ κ Hy.kap Hy.expSemi Hy.locInv ⟨w, hw⟩)
  apply prL_inj
  intro s' hs'
  rw [prL_gEL Hy s' hs', prL_of_lt s' hs', prL_of_lt s' hs']
  have hmL : C.t c (κ • (latOf C).γ c w) ∈ W.N T := Hy.kap _ hγ
  have hmR : C.t c (κ • w) ∈ W.N T := Hy.kap _ hw
  change Ring.inverse (HahnSeries.ofPowerSeries ℤ (KsW W s') (rhoL hR c s' κ)) •
      expN Lb s' T c ⟨C.t c (κ • (latOf C).γ c w), hmL⟩ =
    (levW W uZ ιZ s').γ (Ring.inverse (HahnSeries.ofPowerSeries ℤ (KsW W s') (rhoL hR c s' κ)) •
      expN Lb s' T c ⟨C.t c (κ • w), hmR⟩)
  by_cases hX : IsUnit (HahnSeries.ofPowerSeries ℤ (KsW W s') (rhoL hR c s' κ))
  · rw [Level.γ, graded_semilinear_holds,
      Pf_LvEquiv_grd_expN Lb uZ ιZ hT levB_Γ hK huZ s' ⟨C.t c (κ • w), hmR⟩]
    apply Pf_LvEquiv_cancel _ (HahnSeries.ofPowerSeries ℤ (KsW W s') (rhoL hR c s' ((baseIdOf hR).Bs.γ κ)))
      _ _ _ hX
    · rw [← Hy.gamRho s' κ, ← Pf_LvEquiv_grdB_mul, Ring.inverse_mul_cancel _ hX, Pf_LvEquiv_grdB_one]
    · have hN : W.γD T W.gamK (C.t c (κ • w)) ∈ W.N T := W.N_Γ T W.gamK _ hmR
      rw [← Hy.expSemi s' ((baseIdOf hR).Bs.γ κ) ⟨_, hmL⟩ ((W.N T).smul_mem _ hmL),
        ← Hy.expSemi s' κ ⟨_, hN⟩ ((W.N T).smul_mem _ hN)]
      congr 1
      apply Subtype.ext
      change (baseIdOf hR).d ((baseIdOf hR).Bs.γ κ) • C.t c (κ • (latOf C).γ c w) =
        (baseIdOf hR).d κ • W.γD T W.gamK (C.t c (κ • w))
      rw [← t_γ, (latOf C).γ_semi, C.t_smul, C.t_smul]
      exact smul_comm _ _ _
  · rw [Ring.inverse_non_unit _ hX, zero_smul, zero_smul, map_zero]
end Formalism.MainNotions.N.Ln03.Pf
