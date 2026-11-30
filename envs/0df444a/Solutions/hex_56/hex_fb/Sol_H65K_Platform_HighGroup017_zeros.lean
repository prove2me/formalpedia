-- Prove2me | solution 1 for H65K.Platform.HighGroup017.zeros
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T07:12:29.0384+00:00
-- url     : https://prove2.me/submissions/7f81d5d7-d71c-456b-9d38-28bd647f3a1a

import Theorems.hex_39.hex_84.Thm_TaoFivePrimes_arda_rh65k_arithmetic_group068
import Theorems.hex_ec.hex_65.Thm_TaoFivePrimes_arda_rh65k_arithmetic_group069
import Theorems.hex_a8.hex_43.Thm_TaoFivePrimes_arda_rh65k_arithmetic_group070
import Theorems.hex_d6.hex_6b.Thm_TaoFivePrimes_arda_rh65k_arithmetic_group071
import Theorems.hex_5e.hex_7d.Thm_RS5_bandZeros_of_ok
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH65K_0544
theorem checked : RS5.bandOK' samples = true := ((TaoFivePrimes.arda_rh65k_arithmetic_group068).1).1
end RH65K_0544

namespace RH65K_0545
theorem checked : RS5.bandOK' samples = true := (((TaoFivePrimes.arda_rh65k_arithmetic_group068).2).1).1
end RH65K_0545

namespace RH65K_0546
theorem checked : RS5.bandOK' samples = true := ((((TaoFivePrimes.arda_rh65k_arithmetic_group068).2).2).1).1
end RH65K_0546

namespace RH65K_0547
theorem checked : RS5.bandOK' samples = true := (((((TaoFivePrimes.arda_rh65k_arithmetic_group068).2).2).2).1).1
end RH65K_0547

namespace RH65K_0548
theorem checked : RS5.bandOK' samples = true := ((((((TaoFivePrimes.arda_rh65k_arithmetic_group068).2).2).2).2).1).1
end RH65K_0548

namespace RH65K_0549
theorem checked : RS5.bandOK' samples = true := (((((((TaoFivePrimes.arda_rh65k_arithmetic_group068).2).2).2).2).2).1).1
end RH65K_0549

namespace RH65K_0550
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group068).2).2).2).2).2).2).1).1
end RH65K_0550

namespace RH65K_0551
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group068).2).2).2).2).2).2).2).1
end RH65K_0551

namespace RH65K_0552
theorem checked : RS5.bandOK' samples = true := ((TaoFivePrimes.arda_rh65k_arithmetic_group069).1).1
end RH65K_0552

namespace RH65K_0553
theorem checked : RS5.bandOK' samples = true := (((TaoFivePrimes.arda_rh65k_arithmetic_group069).2).1).1
end RH65K_0553

namespace RH65K_0554
theorem checked : RS5.bandOK' samples = true := ((((TaoFivePrimes.arda_rh65k_arithmetic_group069).2).2).1).1
end RH65K_0554

namespace RH65K_0555
theorem checked : RS5.bandOK' samples = true := (((((TaoFivePrimes.arda_rh65k_arithmetic_group069).2).2).2).1).1
end RH65K_0555

namespace RH65K_0556
theorem checked : RS5.bandOK' samples = true := ((((((TaoFivePrimes.arda_rh65k_arithmetic_group069).2).2).2).2).1).1
end RH65K_0556

namespace RH65K_0557
theorem checked : RS5.bandOK' samples = true := (((((((TaoFivePrimes.arda_rh65k_arithmetic_group069).2).2).2).2).2).1).1
end RH65K_0557

namespace RH65K_0558
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group069).2).2).2).2).2).2).1).1
end RH65K_0558

namespace RH65K_0559
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group069).2).2).2).2).2).2).2).1
end RH65K_0559

namespace RH65K_0560
theorem checked : RS5.bandOK' samples = true := ((TaoFivePrimes.arda_rh65k_arithmetic_group070).1).1
end RH65K_0560

namespace RH65K_0561
theorem checked : RS5.bandOK' samples = true := (((TaoFivePrimes.arda_rh65k_arithmetic_group070).2).1).1
end RH65K_0561

namespace RH65K_0562
theorem checked : RS5.bandOK' samples = true := ((((TaoFivePrimes.arda_rh65k_arithmetic_group070).2).2).1).1
end RH65K_0562

namespace RH65K_0563
theorem checked : RS5.bandOK' samples = true := (((((TaoFivePrimes.arda_rh65k_arithmetic_group070).2).2).2).1).1
end RH65K_0563

namespace RH65K_0564
theorem checked : RS5.bandOK' samples = true := ((((((TaoFivePrimes.arda_rh65k_arithmetic_group070).2).2).2).2).1).1
end RH65K_0564

namespace RH65K_0565
theorem checked : RS5.bandOK' samples = true := (((((((TaoFivePrimes.arda_rh65k_arithmetic_group070).2).2).2).2).2).1).1
end RH65K_0565

namespace RH65K_0566
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group070).2).2).2).2).2).2).1).1
end RH65K_0566

namespace RH65K_0567
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group070).2).2).2).2).2).2).2).1
end RH65K_0567

namespace RH65K_0568
theorem checked : RS5.bandOK' samples = true := ((TaoFivePrimes.arda_rh65k_arithmetic_group071).1).1
end RH65K_0568

namespace RH65K_0569
theorem checked : RS5.bandOK' samples = true := (((TaoFivePrimes.arda_rh65k_arithmetic_group071).2).1).1
end RH65K_0569

namespace RH65K_0570
theorem checked : RS5.bandOK' samples = true := ((((TaoFivePrimes.arda_rh65k_arithmetic_group071).2).2).1).1
end RH65K_0570

namespace RH65K_0571
theorem checked : RS5.bandOK' samples = true := (((((TaoFivePrimes.arda_rh65k_arithmetic_group071).2).2).2).1).1
end RH65K_0571

namespace RH65K_0572
theorem checked : RS5.bandOK' samples = true := ((((((TaoFivePrimes.arda_rh65k_arithmetic_group071).2).2).2).2).1).1
end RH65K_0572

namespace RH65K_0573
theorem checked : RS5.bandOK' samples = true := (((((((TaoFivePrimes.arda_rh65k_arithmetic_group071).2).2).2).2).2).1).1
end RH65K_0573

namespace RH65K_0574
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group071).2).2).2).2).2).2).1).1
end RH65K_0574

namespace RH65K_0575
theorem checked : RS5.bandOK' samples = true := ((((((((TaoFivePrimes.arda_rh65k_arithmetic_group071).2).2).2).2).2).2).2).1
end RH65K_0575

namespace H65K_PlatformHighBatch0544
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0544.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0544.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0544.samples = true
  exact RH65K_0544.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4042205117 : ℝ) / 65536) ((4047870794 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4042205117 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0544.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4047870794 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0544.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0544

namespace H65K_PlatformHighBatch0545
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0545.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0545.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0545.samples = true
  exact RH65K_0545.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4047870794 : ℝ) / 65536) ((4053561797 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4047870794 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0545.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4053561797 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0545.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0545

namespace H65K_PlatformHighBatch0546
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0546.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0546.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0546.samples = true
  exact RH65K_0546.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4053561797 : ℝ) / 65536) ((4059258134 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4053561797 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0546.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4059258134 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0546.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0546

namespace H65K_PlatformHighBatch0547
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0547.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0547.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0547.samples = true
  exact RH65K_0547.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4059258134 : ℝ) / 65536) ((4064939641 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4059258134 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0547.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4064939641 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0547.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0547

namespace H65K_PlatformHighBatch0548
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0548.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0548.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0548.samples = true
  exact RH65K_0548.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4064939641 : ℝ) / 65536) ((4070642495 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4064939641 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0548.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4070642495 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0548.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0548

namespace H65K_PlatformHighBatch0549
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0549.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0549.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0549.samples = true
  exact RH65K_0549.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4070642495 : ℝ) / 65536) ((4076311165 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4070642495 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0549.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4076311165 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0549.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0549

namespace H65K_PlatformHighBatch0550
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0550.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0550.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0550.samples = true
  exact RH65K_0550.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4076311165 : ℝ) / 65536) ((4081990947 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4076311165 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0550.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4081990947 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0550.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0550

namespace H65K_PlatformHighBatch0551
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0551.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0551.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0551.samples = true
  exact RH65K_0551.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4081990947 : ℝ) / 65536) ((4087654168 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4081990947 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0551.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4087654168 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0551.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0551

namespace H65K_PlatformHighBatch0552
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0552.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0552.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0552.samples = true
  exact RH65K_0552.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4087654168 : ℝ) / 65536) ((4093370286 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4087654168 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0552.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4093370286 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0552.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0552

namespace H65K_PlatformHighBatch0553
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0553.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0553.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0553.samples = true
  exact RH65K_0553.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4093370286 : ℝ) / 65536) ((4099052649 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4093370286 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0553.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4099052649 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0553.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0553

namespace H65K_PlatformHighBatch0554
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0554.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0554.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0554.samples = true
  exact RH65K_0554.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4099052649 : ℝ) / 65536) ((4104730840 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4099052649 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0554.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4104730840 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0554.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0554

namespace H65K_PlatformHighBatch0555
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0555.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0555.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0555.samples = true
  exact RH65K_0555.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4104730840 : ℝ) / 65536) ((4110403534 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4104730840 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0555.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4110403534 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0555.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0555

namespace H65K_PlatformHighBatch0556
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0556.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0556.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0556.samples = true
  exact RH65K_0556.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4110403534 : ℝ) / 65536) ((4116073016 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4110403534 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0556.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4116073016 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0556.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0556

namespace H65K_PlatformHighBatch0557
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0557.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0557.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0557.samples = true
  exact RH65K_0557.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4116073016 : ℝ) / 65536) ((4121766566 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4116073016 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0557.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4121766566 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0557.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0557

namespace H65K_PlatformHighBatch0558
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0558.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0558.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0558.samples = true
  exact RH65K_0558.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4121766566 : ℝ) / 65536) ((4127422497 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4121766566 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0558.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4127422497 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0558.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0558

namespace H65K_PlatformHighBatch0559
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0559.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0559.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0559.samples = true
  exact RH65K_0559.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4127422497 : ℝ) / 65536) ((4133126969 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4127422497 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0559.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4133126969 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0559.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0559

namespace H65K_PlatformHighBatch0560
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0560.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0560.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0560.samples = true
  exact RH65K_0560.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4133126969 : ℝ) / 65536) ((4138777034 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4133126969 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0560.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4138777034 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0560.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0560

namespace H65K_PlatformHighBatch0561
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0561.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0561.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0561.samples = true
  exact RH65K_0561.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4138777034 : ℝ) / 65536) ((4144463297 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4138777034 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0561.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4144463297 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0561.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0561

namespace H65K_PlatformHighBatch0562
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0562.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0562.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0562.samples = true
  exact RH65K_0562.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4144463297 : ℝ) / 65536) ((4150134384 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4144463297 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0562.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4150134384 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0562.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0562

namespace H65K_PlatformHighBatch0563
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0563.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0563.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0563.samples = true
  exact RH65K_0563.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4150134384 : ℝ) / 65536) ((4155801522 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4150134384 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0563.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4155801522 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0563.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0563

namespace H65K_PlatformHighBatch0564
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0564.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0564.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0564.samples = true
  exact RH65K_0564.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4155801522 : ℝ) / 65536) ((4161479477 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4155801522 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0564.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4161479477 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0564.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0564

namespace H65K_PlatformHighBatch0565
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0565.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0565.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0565.samples = true
  exact RH65K_0565.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4161479477 : ℝ) / 65536) ((4167142337 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4161479477 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0565.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4167142337 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0565.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0565

namespace H65K_PlatformHighBatch0566
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0566.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0566.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0566.samples = true
  exact RH65K_0566.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4167142337 : ℝ) / 65536) ((4172836557 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4167142337 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0566.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4172836557 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0566.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0566

namespace H65K_PlatformHighBatch0567
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0567.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0567.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0567.samples = true
  exact RH65K_0567.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4172836557 : ℝ) / 65536) ((4178482975 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4172836557 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0567.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4178482975 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0567.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0567

namespace H65K_PlatformHighBatch0568
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0568.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0568.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0568.samples = true
  exact RH65K_0568.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4178482975 : ℝ) / 65536) ((4184171083 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4178482975 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0568.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4184171083 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0568.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0568

namespace H65K_PlatformHighBatch0569
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0569.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0569.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0569.samples = true
  exact RH65K_0569.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4184171083 : ℝ) / 65536) ((4189814997 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4184171083 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0569.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4189814997 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0569.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0569

namespace H65K_PlatformHighBatch0570
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0570.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0570.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0570.samples = true
  exact RH65K_0570.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4189814997 : ℝ) / 65536) ((4195497194 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4189814997 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0570.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4195497194 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0570.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0570

namespace H65K_PlatformHighBatch0571
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0571.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0571.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0571.samples = true
  exact RH65K_0571.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4195497194 : ℝ) / 65536) ((4201148506 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4195497194 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0571.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4201148506 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0571.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0571

namespace H65K_PlatformHighBatch0572
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0572.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0572.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0572.samples = true
  exact RH65K_0572.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4201148506 : ℝ) / 65536) ((4206823629 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4201148506 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0572.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4206823629 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0572.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0572

namespace H65K_PlatformHighBatch0573
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0573.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0573.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0573.samples = true
  exact RH65K_0573.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4206823629 : ℝ) / 65536) ((4212463801 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4206823629 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0573.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4212463801 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0573.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0573

namespace H65K_PlatformHighBatch0574
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0574.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0574.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0574.samples = true
  exact RH65K_0574.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4212463801 : ℝ) / 65536) ((4218144138 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4212463801 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0574.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4218144138 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0574.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0574

namespace H65K_PlatformHighBatch0575
noncomputable def dummy : RS5.Sample := ⟨0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
noncomputable def first : RS5.Sample := (RH65K_0575.samples.drop 0).getD 0 dummy
noncomputable def rest : List RS5.Sample := RH65K_0575.samples.drop 1
theorem inputOK : RS5.bandOK' (first :: rest) = true := by
  change RS5.bandOK' RH65K_0575.samples = true
  exact RH65K_0575.checked
theorem changes : RS5.chgBy RS5.Sample.pos (first :: rest) = 127 := by
  decide +kernel
theorem zeros : RS5.BandZeros ((4218144138 : ℝ) / 65536) ((4223826555 : ℝ) / 65536) 127 := by
  have hz := RS5.bandZeros_of_ok_prime first rest inputOK
  rw [changes] at hz
  have hlo : first.t = ((4218144138 : ℝ) / 65536) := by
    norm_num [first, dummy, RH65K_0575.samples, RS5.Sample.t]
  have hhi : (RS5.lastOf first rest).t = ((4223826555 : ℝ) / 65536) := by
    norm_num [first, rest, dummy, RH65K_0575.samples, RS5.lastOf, RS5.Sample.t]
  rw [hlo, hhi] at hz
  exact hz
end H65K_PlatformHighBatch0575

theorem solution : RS5.BandZeros ((4042205117 : ℝ) / 65536) ((4223826555 : ℝ) / 65536) 4064 := by
  have h0 := H65K_PlatformHighBatch0544.zeros
  have h1 := h0.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0545.zeros
  have h2 := h1.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0546.zeros
  have h3 := h2.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0547.zeros
  have h4 := h3.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0548.zeros
  have h5 := h4.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0549.zeros
  have h6 := h5.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0550.zeros
  have h7 := h6.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0551.zeros
  have h8 := h7.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0552.zeros
  have h9 := h8.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0553.zeros
  have h10 := h9.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0554.zeros
  have h11 := h10.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0555.zeros
  have h12 := h11.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0556.zeros
  have h13 := h12.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0557.zeros
  have h14 := h13.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0558.zeros
  have h15 := h14.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0559.zeros
  have h16 := h15.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0560.zeros
  have h17 := h16.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0561.zeros
  have h18 := h17.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0562.zeros
  have h19 := h18.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0563.zeros
  have h20 := h19.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0564.zeros
  have h21 := h20.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0565.zeros
  have h22 := h21.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0566.zeros
  have h23 := h22.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0567.zeros
  have h24 := h23.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0568.zeros
  have h25 := h24.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0569.zeros
  have h26 := h25.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0570.zeros
  have h27 := h26.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0571.zeros
  have h28 := h27.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0572.zeros
  have h29 := h28.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0573.zeros
  have h30 := h29.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0574.zeros
  have h31 := h30.glue (by norm_num) (by norm_num) H65K_PlatformHighBatch0575.zeros
  exact h31
