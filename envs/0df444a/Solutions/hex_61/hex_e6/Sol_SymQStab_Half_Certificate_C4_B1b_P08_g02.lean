-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P08_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:43:14.109721+00:00
-- url     : https://prove2.me/submissions/9c1b28f7-ae40-49e6-8afd-78676e369dc5

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B1b_sub_162_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16710981 16710981) (.lf 22086486 22086486)) (.spT (.lf 16701115 16701115) (.lf 22073447 22073447))) (.spC (.spT (.lf 27461992 27461992) (.lf 29780121 30252140)) (.spT (.lf 27445780 27445780) (.lf 29765587 30237606)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_162_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16691367 16691367) (.lf 22060564 22060564)) (.spT (.lf 16681736 16681736) (.lf 22047834 22047834))) (.spC (.spT (.lf 27429760 27429760) (.lf 29751053 30211055)) (.spT (.lf 27413932 27413932) (.lf 29736533 30196535)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_162_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16672221 16672221) (.lf 22035258 22035258)) (.spT (.lf 16662822 16662822) (.lf 22022836 22022836))) (.spC (.spT (.lf 27398296 27398296) (.lf 29722013 30169997)) (.spT (.lf 27382850 27382850) (.lf 29707508 30155492)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_162_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16653538 16653538) (.lf 22010566 22010566)) (.spT (.lf 16644369 16644369) (.lf 21998448 21998448))) (.spC (.spT (.lf 27367593 27367593) (.lf 29693002 30128992)) (.spT (.lf 27352526 27352526) (.lf 29678511 30114500)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_162_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16635315 16635315) (.lf 21986481 21986481)) (.spT (.lf 16626375 16626375) (.lf 21974665 21974665))) (.spC (.spT (.lf 27337647 27337647) (.lf 29664019 30099930)) (.spT (.lf 27322955 27322955) (.lf 29649542 30070975)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_162_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16617549 16617549) (.lf 21963000 21963000)) (.spT (.lf 16608836 16608836) (.lf 21951484 21951484))) (.spC (.spT (.lf 27308450 27308450) (.lf 29635064 30059005)) (.spT (.lf 27294132 27294132) (.lf 29620601 30030078)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_162_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16600236 16600236) (.lf 21940118 21940118)) (.spT (.lf 16591749 16591749) (.lf 21928900 21928900))) (.spC (.spT (.lf 27279999 27279999) (.lf 29606152 30018184)) (.spT (.lf 27266052 27266052) (.lf 29591696 30003728)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_162_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16583374 16583374) (.lf 21917831 21917831)) (.spT (.lf 16575110 16575110) (.lf 21906909 21906909))) (.spC (.spT (.lf 27252288 27252288) (.lf 29577254 29977333)) (.spT (.lf 27238709 27238709) (.lf 29577254 29962891)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_162 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16710981 16710981) (.lf 22086486 22086486)) (.spT (.lf 16701115 16701115) (.lf 22073447 22073447))) (.spC (.spT (.lf 27461992 27461992) (.lf 29780121 30252140)) (.spT (.lf 27445780 27445780) (.lf 29765587 30237606)))) (.spT (.spC (.spT (.lf 16691367 16691367) (.lf 22060564 22060564)) (.spT (.lf 16681736 16681736) (.lf 22047834 22047834))) (.spC (.spT (.lf 27429760 27429760) (.lf 29751053 30211055)) (.spT (.lf 27413932 27413932) (.lf 29736533 30196535))))) (.spC (.spT (.spC (.spT (.lf 16672221 16672221) (.lf 22035258 22035258)) (.spT (.lf 16662822 16662822) (.lf 22022836 22022836))) (.spC (.spT (.lf 27398296 27398296) (.lf 29722013 30169997)) (.spT (.lf 27382850 27382850) (.lf 29707508 30155492)))) (.spT (.spC (.spT (.lf 16653538 16653538) (.lf 22010566 22010566)) (.spT (.lf 16644369 16644369) (.lf 21998448 21998448))) (.spC (.spT (.lf 27367593 27367593) (.lf 29693002 30128992)) (.spT (.lf 27352526 27352526) (.lf 29678511 30114500)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16635315 16635315) (.lf 21986481 21986481)) (.spT (.lf 16626375 16626375) (.lf 21974665 21974665))) (.spC (.spT (.lf 27337647 27337647) (.lf 29664019 30099930)) (.spT (.lf 27322955 27322955) (.lf 29649542 30070975)))) (.spT (.spC (.spT (.lf 16617549 16617549) (.lf 21963000 21963000)) (.spT (.lf 16608836 16608836) (.lf 21951484 21951484))) (.spC (.spT (.lf 27308450 27308450) (.lf 29635064 30059005)) (.spT (.lf 27294132 27294132) (.lf 29620601 30030078))))) (.spC (.spT (.spC (.spT (.lf 16600236 16600236) (.lf 21940118 21940118)) (.spT (.lf 16591749 16591749) (.lf 21928900 21928900))) (.spC (.spT (.lf 27279999 27279999) (.lf 29606152 30018184)) (.spT (.lf 27266052 27266052) (.lf 29591696 30003728)))) (.spT (.spC (.spT (.lf 16583374 16583374) (.lf 21917831 21917831)) (.spT (.lf 16575110 16575110) (.lf 21906909 21906909))) (.spC (.spT (.lf 27252288 27252288) (.lf 29577254 29977333)) (.spT (.lf 27238709 27238709) (.lf 29577254 29962891))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B1b_sub_162_p0 c4_B1b_sub_162_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B1b_sub_162_p2 c4_B1b_sub_162_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B1b_sub_162_p4 c4_B1b_sub_162_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B1b_sub_162_p6 c4_B1b_sub_162_p7)))

private theorem c4_B1b_sub_163_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16566958 16566958) (.lf 21896135 21896135)) (.spT (.lf 16558917 16558917) (.lf 21885508 21885508))) (.spC (.spT (.lf 27225312 27225312) (.lf 29548264 29944193)) (.spT (.lf 27212098 27212098) (.lf 29548264 29929765)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_163_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16550987 16550987) (.lf 21875027 21875027)) (.spT (.lf 16543167 16543167) (.lf 21864692 21864692))) (.spC (.spT (.lf 27199066 27199066) (.lf 29533836 29917870)) (.spT (.lf 27186216 27186216) (.lf 29519415 29903450)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_163_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16535458 16535458) (.lf 21854502 21854502)) (.spT (.lf 16527857 16527857) (.lf 21844457 21844457))) (.spC (.spT (.lf 27173546 27173546) (.lf 29519408 29881238)) (.spT (.lf 27161056 27161056) (.lf 29505001 29866831)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_163_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16520367 16520367) (.lf 21834556 21834556)) (.spT (.lf 16512985 16512985) (.lf 21824800 21824800))) (.spC (.spT (.lf 27148746 27148746) (.lf 29490594 29850815)) (.spT (.lf 27136615 27136615) (.lf 29476195 29836415)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_163_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16505712 16505712) (.lf 21815187 21815187)) (.spT (.lf 16498547 16498547) (.lf 21805717 21805717))) (.spC (.spT (.lf 27124662 27124662) (.lf 29476328 29822117)) (.spT (.lf 27112888 27112888) (.lf 29461942 29807732)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_163_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16491490 16491490) (.lf 21796390 21796390)) (.spT (.lf 16484541 16484541) (.lf 21787206 21787206))) (.spC (.spT (.lf 27101291 27101291) (.lf 29447564 29781506)) (.spT (.lf 27089871 27089871) (.lf 29433185 29767127)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_163_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16477699 16477699) (.lf 21778163 21778163)) (.spT (.lf 16470964 16470964) (.lf 21769262 21769262))) (.spC (.spT (.lf 27078628 27078628) (.lf 29433185 29752702)) (.spT (.lf 27067560 27067560) (.lf 29418820 29738338)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_163_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16464336 16464336) (.lf 21760502 21760502)) (.spT (.lf 16457815 16457815) (.lf 21751883 21751883))) (.spC (.spT (.lf 27056668 27056668) (.lf 29404456 29726502)) (.spT (.lf 27045951 27045951) (.lf 29404456 29712145)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_163 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16566958 16566958) (.lf 21896135 21896135)) (.spT (.lf 16558917 16558917) (.lf 21885508 21885508))) (.spC (.spT (.lf 27225312 27225312) (.lf 29548264 29944193)) (.spT (.lf 27212098 27212098) (.lf 29548264 29929765)))) (.spT (.spC (.spT (.lf 16550987 16550987) (.lf 21875027 21875027)) (.spT (.lf 16543167 16543167) (.lf 21864692 21864692))) (.spC (.spT (.lf 27199066 27199066) (.lf 29533836 29917870)) (.spT (.lf 27186216 27186216) (.lf 29519415 29903450))))) (.spC (.spT (.spC (.spT (.lf 16535458 16535458) (.lf 21854502 21854502)) (.spT (.lf 16527857 16527857) (.lf 21844457 21844457))) (.spC (.spT (.lf 27173546 27173546) (.lf 29519408 29881238)) (.spT (.lf 27161056 27161056) (.lf 29505001 29866831)))) (.spT (.spC (.spT (.lf 16520367 16520367) (.lf 21834556 21834556)) (.spT (.lf 16512985 16512985) (.lf 21824800 21824800))) (.spC (.spT (.lf 27148746 27148746) (.lf 29490594 29850815)) (.spT (.lf 27136615 27136615) (.lf 29476195 29836415)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16505712 16505712) (.lf 21815187 21815187)) (.spT (.lf 16498547 16498547) (.lf 21805717 21805717))) (.spC (.spT (.lf 27124662 27124662) (.lf 29476328 29822117)) (.spT (.lf 27112888 27112888) (.lf 29461942 29807732)))) (.spT (.spC (.spT (.lf 16491490 16491490) (.lf 21796390 21796390)) (.spT (.lf 16484541 16484541) (.lf 21787206 21787206))) (.spC (.spT (.lf 27101291 27101291) (.lf 29447564 29781506)) (.spT (.lf 27089871 27089871) (.lf 29433185 29767127))))) (.spC (.spT (.spC (.spT (.lf 16477699 16477699) (.lf 21778163 21778163)) (.spT (.lf 16470964 16470964) (.lf 21769262 21769262))) (.spC (.spT (.lf 27078628 27078628) (.lf 29433185 29752702)) (.spT (.lf 27067560 27067560) (.lf 29418820 29738338)))) (.spT (.spC (.spT (.lf 16464336 16464336) (.lf 21760502 21760502)) (.spT (.lf 16457815 16457815) (.lf 21751883 21751883))) (.spC (.spT (.lf 27056668 27056668) (.lf 29404456 29726502)) (.spT (.lf 27045951 27045951) (.lf 29404456 29712145))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B1b_sub_163_p0 c4_B1b_sub_163_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B1b_sub_163_p2 c4_B1b_sub_163_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B1b_sub_163_p4 c4_B1b_sub_163_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B1b_sub_163_p6 c4_B1b_sub_163_p7)))

private theorem c4_B1b_sub_164_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16451400 16451400) (.lf 21743404 21743404)) (.spT (.lf 16445090 16445090) (.lf 21735066 21735066))) (.spC (.spT (.lf 27035409 27035409) (.lf 29392206 29703260)) (.spT (.lf 27025041 27025041) (.lf 29377855 29688908)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_164_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16438887 16438887) (.lf 21726866 21726866)) (.spT (.lf 16432789 16432789) (.lf 21718806 21718806))) (.spC (.spT (.lf 27014846 27014846) (.lf 29377862 29677097)) (.spT (.lf 27004824 27004824) (.lf 29363517 29662752)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_164_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16426795 16426795) (.lf 21710886 21710886)) (.spT (.lf 16420907 16420907) (.lf 21703103 21703103))) (.spC (.spT (.lf 26994976 26994976) (.lf 29363517 29648361)) (.spT (.lf 26985299 26985299) (.lf 29349186 29634031)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_164_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16415123 16415123) (.lf 21695459 21695459)) (.spT (.lf 16409444 16409444) (.lf 21687953 21687953))) (.spC (.spT (.lf 26975795 26975795) (.lf 29349179 29622223)) (.spT (.lf 26966461 26966461) (.lf 29334856 29607900)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_164_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16403869 16403869) (.lf 21680584 21680584)) (.spT (.lf 16398398 16398398) (.lf 21673353 21673353))) (.spC (.spT (.lf 26957299 26957299) (.lf 29320539 29596093)) (.spT (.lf 26948308 26948308) (.lf 29320539 29581777)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_164_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16393030 16393030) (.lf 21666258 21666258)) (.spT (.lf 16387765 16387765) (.lf 21659301 21659301))) (.spC (.spT (.lf 26939487 26939487) (.lf 29306229 29567444)) (.spT (.lf 26930836 26930836) (.lf 29306229 29553134)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_164_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16382604 16382604) (.lf 21652479 21652479)) (.spT (.lf 16377546 16377546) (.lf 21645794 21645794))) (.spC (.spT (.lf 26922354 26922354) (.lf 29291920 29541346)) (.spT (.lf 26914042 26914042) (.lf 29291920 29541346)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_164_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16372590 16372590) (.lf 21639244 21639244)) (.spT (.lf 16367737 16367737) (.lf 21632830 21632830))) (.spC (.spT (.lf 26905898 26905898) (.lf 29291913 29529561)) (.spT (.lf 26897923 26897923) (.lf 29277617 29515266)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_164 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16451400 16451400) (.lf 21743404 21743404)) (.spT (.lf 16445090 16445090) (.lf 21735066 21735066))) (.spC (.spT (.lf 27035409 27035409) (.lf 29392206 29703260)) (.spT (.lf 27025041 27025041) (.lf 29377855 29688908)))) (.spT (.spC (.spT (.lf 16438887 16438887) (.lf 21726866 21726866)) (.spT (.lf 16432789 16432789) (.lf 21718806 21718806))) (.spC (.spT (.lf 27014846 27014846) (.lf 29377862 29677097)) (.spT (.lf 27004824 27004824) (.lf 29363517 29662752))))) (.spC (.spT (.spC (.spT (.lf 16426795 16426795) (.lf 21710886 21710886)) (.spT (.lf 16420907 16420907) (.lf 21703103 21703103))) (.spC (.spT (.lf 26994976 26994976) (.lf 29363517 29648361)) (.spT (.lf 26985299 26985299) (.lf 29349186 29634031)))) (.spT (.spC (.spT (.lf 16415123 16415123) (.lf 21695459 21695459)) (.spT (.lf 16409444 16409444) (.lf 21687953 21687953))) (.spC (.spT (.lf 26975795 26975795) (.lf 29349179 29622223)) (.spT (.lf 26966461 26966461) (.lf 29334856 29607900)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16403869 16403869) (.lf 21680584 21680584)) (.spT (.lf 16398398 16398398) (.lf 21673353 21673353))) (.spC (.spT (.lf 26957299 26957299) (.lf 29320539 29596093)) (.spT (.lf 26948308 26948308) (.lf 29320539 29581777)))) (.spT (.spC (.spT (.lf 16393030 16393030) (.lf 21666258 21666258)) (.spT (.lf 16387765 16387765) (.lf 21659301 21659301))) (.spC (.spT (.lf 26939487 26939487) (.lf 29306229 29567444)) (.spT (.lf 26930836 26930836) (.lf 29306229 29553134))))) (.spC (.spT (.spC (.spT (.lf 16382604 16382604) (.lf 21652479 21652479)) (.spT (.lf 16377546 16377546) (.lf 21645794 21645794))) (.spC (.spT (.lf 26922354 26922354) (.lf 29291920 29541346)) (.spT (.lf 26914042 26914042) (.lf 29291920 29541346)))) (.spT (.spC (.spT (.lf 16372590 16372590) (.lf 21639244 21639244)) (.spT (.lf 16367737 16367737) (.lf 21632830 21632830))) (.spC (.spT (.lf 26905898 26905898) (.lf 29291913 29529561)) (.spT (.lf 26897923 26897923) (.lf 29277617 29515266))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B1b_sub_164_p0 c4_B1b_sub_164_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B1b_sub_164_p2 c4_B1b_sub_164_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B1b_sub_164_p4 c4_B1b_sub_164_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B1b_sub_164_p6 c4_B1b_sub_164_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16710981 16710981) (.lf 22086486 22086486)) (.spT (.lf 16701115 16701115) (.lf 22073447 22073447))) (.spC (.spT (.lf 27461992 27461992) (.lf 29780121 30252140)) (.spT (.lf 27445780 27445780) (.lf 29765587 30237606)))) (.spT (.spC (.spT (.lf 16691367 16691367) (.lf 22060564 22060564)) (.spT (.lf 16681736 16681736) (.lf 22047834 22047834))) (.spC (.spT (.lf 27429760 27429760) (.lf 29751053 30211055)) (.spT (.lf 27413932 27413932) (.lf 29736533 30196535))))) (.spC (.spT (.spC (.spT (.lf 16672221 16672221) (.lf 22035258 22035258)) (.spT (.lf 16662822 16662822) (.lf 22022836 22022836))) (.spC (.spT (.lf 27398296 27398296) (.lf 29722013 30169997)) (.spT (.lf 27382850 27382850) (.lf 29707508 30155492)))) (.spT (.spC (.spT (.lf 16653538 16653538) (.lf 22010566 22010566)) (.spT (.lf 16644369 16644369) (.lf 21998448 21998448))) (.spC (.spT (.lf 27367593 27367593) (.lf 29693002 30128992)) (.spT (.lf 27352526 27352526) (.lf 29678511 30114500)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16635315 16635315) (.lf 21986481 21986481)) (.spT (.lf 16626375 16626375) (.lf 21974665 21974665))) (.spC (.spT (.lf 27337647 27337647) (.lf 29664019 30099930)) (.spT (.lf 27322955 27322955) (.lf 29649542 30070975)))) (.spT (.spC (.spT (.lf 16617549 16617549) (.lf 21963000 21963000)) (.spT (.lf 16608836 16608836) (.lf 21951484 21951484))) (.spC (.spT (.lf 27308450 27308450) (.lf 29635064 30059005)) (.spT (.lf 27294132 27294132) (.lf 29620601 30030078))))) (.spC (.spT (.spC (.spT (.lf 16600236 16600236) (.lf 21940118 21940118)) (.spT (.lf 16591749 16591749) (.lf 21928900 21928900))) (.spC (.spT (.lf 27279999 27279999) (.lf 29606152 30018184)) (.spT (.lf 27266052 27266052) (.lf 29591696 30003728)))) (.spT (.spC (.spT (.lf 16583374 16583374) (.lf 21917831 21917831)) (.spT (.lf 16575110 16575110) (.lf 21906909 21906909))) (.spC (.spT (.lf 27252288 27252288) (.lf 29577254 29977333)) (.spT (.lf 27238709 27238709) (.lf 29577254 29962891))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16566958 16566958) (.lf 21896135 21896135)) (.spT (.lf 16558917 16558917) (.lf 21885508 21885508))) (.spC (.spT (.lf 27225312 27225312) (.lf 29548264 29944193)) (.spT (.lf 27212098 27212098) (.lf 29548264 29929765)))) (.spT (.spC (.spT (.lf 16550987 16550987) (.lf 21875027 21875027)) (.spT (.lf 16543167 16543167) (.lf 21864692 21864692))) (.spC (.spT (.lf 27199066 27199066) (.lf 29533836 29917870)) (.spT (.lf 27186216 27186216) (.lf 29519415 29903450))))) (.spC (.spT (.spC (.spT (.lf 16535458 16535458) (.lf 21854502 21854502)) (.spT (.lf 16527857 16527857) (.lf 21844457 21844457))) (.spC (.spT (.lf 27173546 27173546) (.lf 29519408 29881238)) (.spT (.lf 27161056 27161056) (.lf 29505001 29866831)))) (.spT (.spC (.spT (.lf 16520367 16520367) (.lf 21834556 21834556)) (.spT (.lf 16512985 16512985) (.lf 21824800 21824800))) (.spC (.spT (.lf 27148746 27148746) (.lf 29490594 29850815)) (.spT (.lf 27136615 27136615) (.lf 29476195 29836415)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16505712 16505712) (.lf 21815187 21815187)) (.spT (.lf 16498547 16498547) (.lf 21805717 21805717))) (.spC (.spT (.lf 27124662 27124662) (.lf 29476328 29822117)) (.spT (.lf 27112888 27112888) (.lf 29461942 29807732)))) (.spT (.spC (.spT (.lf 16491490 16491490) (.lf 21796390 21796390)) (.spT (.lf 16484541 16484541) (.lf 21787206 21787206))) (.spC (.spT (.lf 27101291 27101291) (.lf 29447564 29781506)) (.spT (.lf 27089871 27089871) (.lf 29433185 29767127))))) (.spC (.spT (.spC (.spT (.lf 16477699 16477699) (.lf 21778163 21778163)) (.spT (.lf 16470964 16470964) (.lf 21769262 21769262))) (.spC (.spT (.lf 27078628 27078628) (.lf 29433185 29752702)) (.spT (.lf 27067560 27067560) (.lf 29418820 29738338)))) (.spT (.spC (.spT (.lf 16464336 16464336) (.lf 21760502 21760502)) (.spT (.lf 16457815 16457815) (.lf 21751883 21751883))) (.spC (.spT (.lf 27056668 27056668) (.lf 29404456 29726502)) (.spT (.lf 27045951 27045951) (.lf 29404456 29712145))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16451400 16451400) (.lf 21743404 21743404)) (.spT (.lf 16445090 16445090) (.lf 21735066 21735066))) (.spC (.spT (.lf 27035409 27035409) (.lf 29392206 29703260)) (.spT (.lf 27025041 27025041) (.lf 29377855 29688908)))) (.spT (.spC (.spT (.lf 16438887 16438887) (.lf 21726866 21726866)) (.spT (.lf 16432789 16432789) (.lf 21718806 21718806))) (.spC (.spT (.lf 27014846 27014846) (.lf 29377862 29677097)) (.spT (.lf 27004824 27004824) (.lf 29363517 29662752))))) (.spC (.spT (.spC (.spT (.lf 16426795 16426795) (.lf 21710886 21710886)) (.spT (.lf 16420907 16420907) (.lf 21703103 21703103))) (.spC (.spT (.lf 26994976 26994976) (.lf 29363517 29648361)) (.spT (.lf 26985299 26985299) (.lf 29349186 29634031)))) (.spT (.spC (.spT (.lf 16415123 16415123) (.lf 21695459 21695459)) (.spT (.lf 16409444 16409444) (.lf 21687953 21687953))) (.spC (.spT (.lf 26975795 26975795) (.lf 29349179 29622223)) (.spT (.lf 26966461 26966461) (.lf 29334856 29607900)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16403869 16403869) (.lf 21680584 21680584)) (.spT (.lf 16398398 16398398) (.lf 21673353 21673353))) (.spC (.spT (.lf 26957299 26957299) (.lf 29320539 29596093)) (.spT (.lf 26948308 26948308) (.lf 29320539 29581777)))) (.spT (.spC (.spT (.lf 16393030 16393030) (.lf 21666258 21666258)) (.spT (.lf 16387765 16387765) (.lf 21659301 21659301))) (.spC (.spT (.lf 26939487 26939487) (.lf 29306229 29567444)) (.spT (.lf 26930836 26930836) (.lf 29306229 29553134))))) (.spC (.spT (.spC (.spT (.lf 16382604 16382604) (.lf 21652479 21652479)) (.spT (.lf 16377546 16377546) (.lf 21645794 21645794))) (.spC (.spT (.lf 26922354 26922354) (.lf 29291920 29541346)) (.spT (.lf 26914042 26914042) (.lf 29291920 29541346)))) (.spT (.spC (.spT (.lf 16372590 16372590) (.lf 21639244 21639244)) (.spT (.lf 16367737 16367737) (.lf 21632830 21632830))) (.spC (.spT (.lf 26905898 26905898) (.lf 29291913 29529561)) (.spT (.lf 26897923 26897923) (.lf 29277617 29515266))))))) = true) :=
  ⟨c4_B1b_sub_162, c4_B1b_sub_163, c4_B1b_sub_164⟩
