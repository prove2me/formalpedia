-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.level_expansion_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:58:37.277103+00:00
-- url     : https://prove2.me/submissions/c549869d-18eb-485f-a549-de2d437cea4a

import Definitions.hex_ff.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PrimitiveRootPowPrime
import Definitions.hex_cd.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CrystallineToDeRhamInjective
import Definitions.hex_6b.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfKapUnit
import Definitions.hex_51.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvLoc
import Definitions.hex_03.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvExp
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_64.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_FrobeniusCoeffSupportBddBelow
import Theorems.hex_8a.hex_fc.Thm_Formalism_MainNotions_N_Ln03_Pf_coord_t_frobenius_iterate
import Theorems.hex_98.hex_2b.Thm_Formalism_MainNotions_N_Ln03_Pf_level_expansion_exponent
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_9e.hex_0d.Thm_Formalism_MainNotions_N_Ln03_Pf_kapUnit_holds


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
open Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n} {ell : ℕ} {H : ℕ → ℕ}
    {κ : PowerSeries O} {r : ℕ} {lam : Fin r → Dc W T c}
    (Hy : LvHyp Lb hR uZ ιZ C c ell (Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell) κ lam) (j M g η : ℕ)
    (kind : ℕ → Kind) (b : ℕ → ℕ) (m : ℕ)
    (hκ : κ = Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell * ∏ s ∈ Finset.range ell, (baseIdOf hR).Bs.p s ^ m)
    (k1b : (lvModel Hy ((baseIdOf hR).Bs.ff' ell j M g) kind b η).K1b)
    (unitsAt : (lvModel Hy ((baseIdOf hR).Bs.ff' ell j M g) kind b η).UnitsAt)
    (hP5 : ∀ i, (latOf C).P5M i m)
    (hQ : ∃ u : (LetA O n)ˣ, W.Q = (u : LetA O n) * qP W)
    (levN_eq : ∀ (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
      W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (Lb.levB T i ζ x k))
    (levB_φ : ∀ (i : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ (x : ↥(W.N T)) (m : ℕ)
      (hx : W.Q ^ m • W.φD T (x : W.DD T) ∈ W.N T) (k : ℤ),
      Lb.levB T i ζ ⟨W.Q ^ m • W.φD T (x : W.DD T), hx⟩ k =
        ∑ᶠ j : ℕ, PowerSeries.coeff j (W.lev i ζ (W.Q ^ m)) •
          (((PD.p : LL) ^ (k - (j : ℤ))) •
            φVB PD (LL := LL) (V := T.V) (Lb.levB T (i - 1) (ζ ^ PD.p) x (k - (j : ℤ)))))
    (lev_φ : ∀ (i : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ f : LetA O n,
      W.lev i ζ (W.φA f) = PowerSeries.rescale (PD.p : LL) (W.lev (i - 1) (ζ ^ PD.p) f))
    (hp0 : (PD.p : LL) ≠ 0)
    (x : C.V) (hx : x ∈ (latOf C).N (c - (ell : ZMod n)))
    (w : ↥((latOf C).W c ell (Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell)))
    (hw : Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell • (w : C.V) = (latOf C).phiIt (c - (ell : ZMod n)) ell x) :
    ∀ s < ell, ∀ k : ℤ,
      cf (prL s (Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell •
        (lvData Hy ((baseIdOf hR).Bs.ff' ell j M g) kind b η).loc s w)) k =
        (1 : KsW W s) ⊗ₜ[LL] frobeniusCoeff Lb T c ell ⟨C.t (c - (ell : ZMod n)) x, hx⟩ k := by
  intro s hs k
  have ht := coord_t_frobenius_iterate C (c - (ell : ZMod n)) x ell
  rw [sub_add_cancel] at ht
  have hkz : C.t c (κ • (w : C.V)) = (baseIdOf hR).d (1 * ∏ r ∈ Finset.range ell, (baseIdOf hR).Bs.p r ^ m) •
      (W.φD T)^[ell] (C.t (c - (ell : ZMod n)) x) := by
    rw [one_mul, hκ, mul_comm, mul_smul, hw, C.t_smul, ht]
  have hexpN := level_expansion_exponent s hs m hP5 hQ levN_eq levB_φ lev_φ hp0 x hx 1 (κ • (w : C.V))
    (Hy.kap w w.2) hkz
  rw [one_mul] at hexpN
  have hunit := kapUnit_holds Hy j M g η kind b m hκ k1b unitsAt s hs
  have e1 : prL s (Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell •
      (lvData Hy ((baseIdOf hR).Bs.ff' ell j M g) kind b η).loc s w) =
      HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s (Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell)) •
        prL s ((lvData Hy ((baseIdOf hR).Bs.ff' ell j M g) kind b η).loc s w) := prL_smul s _ _
  have e2 : prL s ((lvData Hy ((baseIdOf hR).Bs.ff' ell j M g) kind b η).loc s w) =
      Ring.inverse (HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s κ)) •
        expN Lb s T c ⟨C.t c (κ • (w : C.V)), Hy.kap w w.2⟩ := prL_of_lt s hs _
  have e3 : HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s (Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell)) *
      Ring.inverse (HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s κ)) *
        HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s (∏ r ∈ Finset.range ell, (baseIdOf hR).Bs.p r ^ m)) =
        1 := by
    calc _ = Ring.inverse (HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s κ)) *
          (HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s (Formalism.ExponentWindows.abelian₂ (baseIdOf hR).Bs.p H ell)) *
            HahnSeries.ofPowerSeries ℤ (KsW W s)
              (rhoL hR c s (∏ r ∈ Finset.range ell, (baseIdOf hR).Bs.p r ^ m))) := by ring
      _ = Ring.inverse (HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s κ)) *
          HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s κ) := by
        rw [← map_mul (HahnSeries.ofPowerSeries ℤ (KsW W s)), ← map_mul (rhoL hR c s), ← hκ]
      _ = 1 := Ring.inverse_mul_cancel _ hunit
  rw [e1, e2, hexpN, smul_smul, smul_smul, e3, one_smul]
  rfl
end Formalism.MainNotions.N.Ln03.Pf
