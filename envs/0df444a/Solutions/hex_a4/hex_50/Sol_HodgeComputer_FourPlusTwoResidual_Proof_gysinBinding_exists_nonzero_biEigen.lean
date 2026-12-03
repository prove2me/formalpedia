-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBinding_exists_nonzero_biEigen
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:41:13.467128+00:00
-- url     : https://prove2.me/submissions/0a878e60-0543-4138-8766-cbd534cb3065

import Definitions.hex_81.hex_15.Def_HodgeComputerFPT_GlobalOneForm_Part4A
import Theorems.hex_e0.hex_f2.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBinding_r1OneFormClass_ne_zero
import Theorems.hex_98.hex_c4.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindRes_kunnethProj13_of_artSys
import Theorems.hex_de.hex_7b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_derivedBridge_biEigen

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap
open FptGysinBindAlg FptGysinBindP3 FptGlobalOneForm

noncomputable section

private def artSysR1_37 : ArtSysR1 where
  f := gensArtR1
  d := degsArt4
  hf := gensArtR1_homog
  N := 37
  hN := by decide
  hdN := fun j => by fin_cases j <;> decide
  A := artMatR1
  hA_homog := fun i j => (artMatB0_hom i j).map b0ToR1
  hA := fun i => artMatR1_eq i
  hsum_ge := by decide

private lemma etaCoeffR1_eq_artSys_coeff :
    (testNumR1P3 * artSysR1_37.A.det).coeff (diagExpP3 artSysR1_37.N) = etaCoeffR1 := by
  change (testNumR1 * artMatR1.det).coeff (diagExpP3 37) =
    (testNumR1 * artMatR1.det).coeff (Finsupp.equivFunOnFinite.symm fun _ => 37 - 1)
  rfl

end

theorem solution :
    ∃ w : FptCyclicHomotopy.H_dR_cyclic_zeta genericH_isHomogeneous zeta3K zeta3K_sq_add_add_one 3,
      w ≠ 0 ∧
      FptDerivedBridge.applyPullbackC (c := @Field.toCommRing K _)
        (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
          FptDerivedBridge.genericH_sigmaP3)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        FptDerivedBridge.negHC (c := @Field.toCommRing K _) w.1 ∧
      FptDerivedBridge.applyPullbackC (c := @Field.toCommRing K _)
        (f := FptDerivedBridge.jA0_cyclic_to_openTH ≫
          (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι)
        (sX := FptDerivedBridge.A0_cyclic.ι ≫
          FptCyclicHomotopy.sT K FptSymbols.genericH genericH_isHomogeneous)
        (by rw [Category.assoc]; exact FptDerivedBridge.jA0_cyclic_to_openTH_comp_sTH)
        FptDerivedBridge.hA0_cyclic_cov
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        FptDerivedBridge.zeroHC (c := @Field.toCommRing K _) :=
  HodgeComputer.FourPlusTwoResidual.Proof.derivedBridge_biEigen
    (HodgeComputer.FourPlusTwoResidual.Proof.gysinBindRes_kunnethProj13_of_artSys
      artSysR1_37 rfl rfl
      (by
        rw [etaCoeffR1_eq_artSys_coeff]
        exact HodgeComputer.FourPlusTwoResidual.Proof.gysinBinding_r1OneFormClass_ne_zero))
