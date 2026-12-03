-- Prove2me | solution 3 for HodgeComputer.FourPlusTwoResidual.certificate
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:43:01.393175+00:00
-- url     : https://prove2.me/submissions/aea66c47-1f1b-40cd-9741-61ba61f11efa

import Definitions.hex_c3.hex_41.Def_HodgeComputerFourPlusTwoResidual
import Theorems.hex_0e.hex_f6.Thm_HodgeComputer_FourPlusTwoResidual_Proof_hasCertificate_of_genericFrameKernel_ne_bot
import Theorems.hex_b8.hex_4d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_genericFrameKernel_ne_bot

set_option autoImplicit false

theorem solution :
    HodgeComputer.HasCertificate
      (n := HodgeComputer.FourPlusTwoResidual.n)
      HodgeComputer.FourPlusTwoResidual.F
      HodgeComputer.FourPlusTwoResidual.A
      HodgeComputer.FourPlusTwoResidual.d
      HodgeComputer.FourPlusTwoResidual.q :=
  HodgeComputer.FourPlusTwoResidual.Proof.hasCertificate_of_genericFrameKernel_ne_bot
    HodgeComputer.FourPlusTwoResidual.Proof.genericFrameKernel_ne_bot
