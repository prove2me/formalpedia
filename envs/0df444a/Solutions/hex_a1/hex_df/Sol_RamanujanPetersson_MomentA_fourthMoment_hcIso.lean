-- Prove2me | solution 1 for RamanujanPetersson.MomentA.fourthMoment_hcIso
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T10:00:01.680652+00:00
-- url     : https://prove2.me/submissions/ce233586-8b06-4a2b-9a2b-4ba83ad021a7

import Mathlib
import Definitions.hex_53.hex_24.Def_RPLib_FX_MoA_034
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.AuxSheaf
  RamanujanPetersson.EtCupB RamanujanPetersson.EtPD2B RamanujanPetersson.EtPBC.C4 RamanujanPetersson.MomentA

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ]
    (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
    (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (N e : ℕ)
    (hF : IsLisseProj Λ F) (hN : 1 < N) (he : e < N) (hpN : ¬ ringChar Fq ∣ N)
    (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : RamanujanPetersson.EtH2W.UpperTriv K F (N : ℚ))
    (r : ℕ) (hK : K4C Fq K Λ ψ F N e r) (hRG : FreeClosedStalks Λ (auxRbar Fq K Λ ψ F N e))
    {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ An K 4) [IsClosedImmersion iV]
    [LocallyOfFiniteType (iV ≫ An.toSpecK K 4)]
    (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
    (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ e)) 4) = 0)
    (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
      x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨
        x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ e)) 4))
    (n : ℕ) :
    Nonempty (hcMod (An.cpt K 2) ((pull (a2Iso K).hom Λ).obj
        (((auxR Fq K Λ ψ F N e 1 ⊗ auxR Fq K Λ ψ F N e 1) ⊗ auxRbar Fq K Λ ψ F N e) ⊗
          auxRbar Fq K Λ ψ F N e)) n ≅
      hcMod (An.cpt K 4) ((push iV Λ).obj ((pull iV Λ).obj
        (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4))) n) := by
  exact ⟨RamanujanPetersson.MomentA.momentIso Fq K Λ ψ p l hl m hΛ F N e hF hN he hpN hψ hFb r hK hRG iV
    hV1 hV2 hV n⟩
