-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindRes_kunnethProj13_of_artSys
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:40:05.790308+00:00
-- url     : https://prove2.me/submissions/e5496c78-7bac-423d-a5d2-17110c77d2b0

import Definitions.hex_31.hex_65.Def_HodgeComputerFPT_DerivedBridge_Trace
import Definitions.hex_25.hex_d0.Def_HodgeComputerFPT_ResidueLawAPI
import Definitions.hex_fa.hex_c5.Def_HodgeComputerFPT_GysinBindGlobalAPI
import Theorems.hex_3d.hex_fc.Thm_HodgeComputer_FourPlusTwoResidual_Proof_derivedBridge_trFunTK_of_cyclic_pi
import Theorems.hex_b2.hex_bc.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindRes_resP3_stdEulerClass

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap
open FptGysinClass FptPurityGlobal FptGysinBindAlg FptGysinBindP3 FptGysinBindGlobal

noncomputable section

private def trTFun {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) : L :=
  FptResidueLaw.trT hS ζ hζ x

private lemma trTFun_add {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x y : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) :
    trTFun hS ζ hζ (FptDerivedBridge.addHC (c := @Field.toCommRing L _) x y) =
      trTFun hS ζ hζ x + trTFun hS ζ hζ y :=
  map_add (FptResidueLaw.trT hS ζ hζ) x y

private lemma trTFun_smul {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0) (a : L)
    (x : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) :
    trTFun hS ζ hζ (FptDerivedBridge.smulHC (c := @Field.toCommRing L _) a x) =
      a * trTFun hS ζ hζ x :=
  map_smul (FptResidueLaw.trT hS ζ hζ) a x

private lemma trTFun_omega {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) :
    trTFun hS ζ hζ
        (FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
          (FptCyclicHomotopy.omegaTK_comp_sT L H hS.isHomog ζ hζ)
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6 x) =
      trTFun hS ζ hζ x :=
  FptResidueLaw.trT_comp_omega hS ζ hζ x

private lemma trTFun_sigma {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0) (hσH : FptCyclicHomotopy.sigmaP3Poly L H = H)
    (x : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) :
    trTFun hS ζ hζ
        (FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
          (FptCyclicHomotopy.sigmaTK_comp_sT L H hS.isHomog hσH)
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6 x) =
      trTFun hS ζ hζ x :=
  FptResidueLaw.trT_comp_sigma hS ζ hζ hσH x

private lemma trTFun_pullback {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (FptCyclicHomotopy.sP3 L) ⟨FptCyclicHomotopy.p3StdCover L⟩ 6) :
    trTFun hS ζ hζ
        (FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
          (FptCyclicHomotopy.piTK_comp_sP3 L H hS.isHomog)
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩
          ⟨FptCyclicHomotopy.p3StdCover L⟩ 6 x) =
      FptResidueLaw.resP3 L x :=
  FptResidueLaw.trT_comp_pullback hS ζ hζ x

private def trFunGeneric : H_dR sTK ⟨tkCover4⟩ 6 → K :=
  FptDerivedBridge.trFunTK_of_cyclic
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)

private lemma trFunGeneric_add (y₁ y₂ : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunGeneric (y₁ + y₂) = trFunGeneric y₁ + trFunGeneric y₂ :=
  FptDerivedBridge.trFunTK_of_cyclic_add
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)
    (trTFun_add FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one) y₁ y₂

private lemma trFunGeneric_smul (a : K) (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunGeneric (a • y) = a * trFunGeneric y :=
  FptDerivedBridge.trFunTK_of_cyclic_smul
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)
    (trTFun_smul FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one) a y

private lemma trFunGeneric_omega (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunGeneric (H_dR_pullback FptPurityGlobal.omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) =
      trFunGeneric y :=
  FptDerivedBridge.trFunTK_of_cyclic_omega
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)
    (trTFun_omega FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one) y

private lemma trFunGeneric_sigma (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunGeneric (H_dR_pullback FptPurityGlobal.sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) =
      trFunGeneric y :=
  FptDerivedBridge.trFunTK_of_cyclic_sigma
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)
    (trTFun_sigma FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one
      FptDerivedBridge.genericH_sigmaP3) y

private lemma trFunGeneric_pi {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    trFunGeneric (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass hN e he)) =
      if e = diagExpP3 N then 1 else 0 := by
  unfold trFunGeneric
  rw [HodgeComputer.FourPlusTwoResidual.Proof.derivedBridge_trFunTK_of_cyclic_pi,
    trTFun_pullback FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one]
  exact HodgeComputer.FourPlusTwoResidual.Proof.gysinBindRes_resP3_stdEulerClass hN e he

end

theorem solution
    (S : ArtSysR1) (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (heta : r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) ≠ 0) :
    kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0 :=
  kunnethProj13_gammaGlob_biEigen_ne_zero_of_r1OneForm_ne_zero S hf hd
    trFunGeneric trFunGeneric_add trFunGeneric_smul trFunGeneric_omega trFunGeneric_sigma
    (fun e he => trFunGeneric_pi S.hN e he) heta
