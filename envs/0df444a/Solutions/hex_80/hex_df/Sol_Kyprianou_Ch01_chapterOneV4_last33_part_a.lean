-- Prove2me | solution 1 for Kyprianou.Ch01.chapterOneV4_last33_part_a
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-17T05:27:10.490676+00:00
-- url     : https://prove2.me/submissions/4786b24f-ad74-4ee6-8d0b-d27dfcaf63ee

import Definitions.hex_e2.hex_40.Def_Kyprianou_Ch01_All67CertificatesZeroBoundaryV4
import Theorems.hex_a2.hex_26.Thm_Kyprianou_Ch01_generalFrullaniImproper
import Theorems.hex_9b.hex_3f.Thm_Kyprianou_Ch01_stableAlphaOneCosineIntegral
import Theorems.hex_28.hex_df.Thm_Kyprianou_Ch01_stableAlphaAboveOneIntegral
import Theorems.hex_f8.hex_b1.Thm_Kyprianou_Ch01_inverseGaussianDensityLaplace
import Theorems.hex_09.hex_a9.Thm_Kyprianou_Ch01_brownianDiscountedLowerPassage
import Theorems.hex_b2.hex_84.Thm_Kyprianou_Ch01_queueLaplaceExponentStrictConvexAndRoot
import Theorems.hex_84.hex_0d.Thm_Kyprianou_Ch01_queueExponentialMartingaleAndPassage
import Theorems.hex_be.hex_a9.Thm_Kyprianou_Ch01_mckeanBarrierCalculusOptimality
import Theorems.hex_e3.hex_de.Thm_Kyprianou_Ch01_stableAlphaOneLogPhase
import Theorems.hex_d7.hex_05.Thm_Kyprianou_Ch01_inverseGaussianLevyExponent
import Theorems.hex_d3.hex_c1.Thm_Kyprianou_Ch01_firstWeakDescendingRenewalPotential
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Kyprianou.Ch01
set_option autoImplicit false
universe u v

theorem solution :
    Kyprianou.Ch01.certificate_generalFrullaniImproper ∧
    Kyprianou.Ch01.certificate_stableAlphaOneCosineIntegral ∧
    Kyprianou.Ch01.certificate_stableAlphaAboveOneIntegral ∧
    Kyprianou.Ch01.certificate_inverseGaussianDensityLaplace ∧
    Kyprianou.Ch01.certificate_brownianDiscountedLowerPassage.{u} ∧
    Kyprianou.Ch01.certificate_queueLaplaceExponentStrictConvexAndRoot ∧
    Kyprianou.Ch01.certificate_queueExponentialMartingaleAndPassage.{u} ∧
    Kyprianou.Ch01.certificate_mckeanBarrierCalculusOptimality ∧
    Kyprianou.Ch01.certificate_stableAlphaOneLogPhase ∧
    Kyprianou.Ch01.certificate_inverseGaussianLevyExponent ∧
    Kyprianou.Ch01.certificate_firstWeakDescendingRenewalPotential.{u} := by
  exact ⟨@generalFrullaniImproper,
    @stableAlphaOneCosineIntegral,
    @stableAlphaAboveOneIntegral,
    @inverseGaussianDensityLaplace,
    @brownianDiscountedLowerPassage,
    @queueLaplaceExponentStrictConvexAndRoot,
    @queueExponentialMartingaleAndPassage,
    @mckeanBarrierCalculusOptimality,
    @stableAlphaOneLogPhase,
    @inverseGaussianLevyExponent,
    @firstWeakDescendingRenewalPotential⟩
